SHELL := /bin/bash
export PYTHONDONTWRITEBYTECODE := 1
export LC_ALL := C.UTF-8
.PHONY: check exact audit pdf sources signatures replay upstream
check: exact audit
	sha256sum --strict --check SHA256SUMS

exact:
	@set -euo pipefail; output=$$(mktemp); trap 'rm -f -- "$$output"' EXIT; \
	python3 -W error verify/verify_zero_float.py | tee "$$output"; cmp "$$output" verify/oracles/exact.txt
	pytest -W error

audit:
	python3 -W error verify/check_package.py

# Rebuild privately and require byte equality with the review copy.
pdf:
	@set -euo pipefail; \
	scratch=$$(mktemp -d); trap 'rm -rf -- "$$scratch"' EXIT; \
	cp paper/main.tex "$$scratch/"; \
	(cd "$$scratch" && for pass in 1 2 3; do \
	pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex > build.txt || { cat build.txt; exit 1; }; done); \
	if grep -E 'Warning|Overfull|Underfull|Missing character|^!|Error:' "$$scratch/main.log"; then exit 1; fi; \
	grep 'Output written on main.pdf (' "$$scratch/main.log"; \
	cmp "$$scratch/main.pdf" paper/main.pdf; sha256sum paper/main.pdf

sources:
	python3 -W error verify/check_package.py --sources
	bash verify/replay_lean.sh sources

signatures:
	bash verify/replay_lean.sh signatures

# Compile lean/ from source, replay every module with leanchecker, compare all queries.
replay:
	bash verify/replay_lean.sh all

# Focused rebuild of the five changed modules inside a copy of the upstream build.
upstream: sources
	bash verify/replay_lean.sh upstream

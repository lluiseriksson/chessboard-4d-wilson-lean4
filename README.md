# Site reflections and the parity chessboard estimate on the four-dimensional torus

Lluís Eriksson, Östersund, Sweden, editor@airr.science

**Release `v1.0.0`. Archived as AIRR record [`ARR-2026-1WB4SZRASM92JBWR`](https://airr.science/papers/ARR-2026-1WB4SZRASM92JBWR/).**

Read the [24-page manuscript](paper/main.pdf) or its [self-contained LaTeX source](paper/main.tex). The [review guide](READY_FOR_GEMINI_REVIEW.md) gives a page-by-page concordance and distinguishes the formal results from the independent finite checks. The provenance files identify the source project.

For real coupling, site reflections spread one orientation over a quarter of its bases. At the explicit nonnegative coupling thresholds, this yields volume-independent Peierls bounds for specified faces and blocks. The intensive cube bound is for one straight blocking step. The quarter is a limitation of site reflections. The stronger full-orientation estimate is expected to follow at nonnegative coupling from the classical link-bisecting reflections of Osterwalder and Seiler, but that step is neither written out nor formalized here, so it enters only as an explicit hypothesis. The continuum construction and the Clay problem remain open in this work.

## What is in the package

| Path | Content |
| --- | --- |
| `paper/` | Manuscript source, PDF and final pdfLaTeX log |
| `lean/` | The 119 Lean modules that the 40 statements depend on, unchanged from the pinned commit, with the root module `ChessboardPaper.lean`, a Lake file, the pinned toolchain and manifest, and the upstream AGPL-3.0 license |
| `verify/signatures/` | Printed types of the 40 declarations, 26 selected definitions, and the concordance |
| `verify/definitions/` | Program and output for the definitional closure of the 40 types: every project constant they depend on, unfolded down to Lean core, Batteries and Mathlib |
| `verify/oracles/` | Axiom readouts, module inventory, `leanchecker` replay list, upstream audit transcript, exact verifier output |
| `verify/*.py`, `verify/replay_lean.sh`, `verify/tests/` | Exact verifier, package audit, build rules, replay script and tests |
| `polish/POLISH_CHANGELOG.md` | Changes made in response to the blind review |

## Reproduce the checks

Run from the package root. The first three commands need neither Lean nor the upstream repository.

| Command | What it checks |
| --- | --- |
| `make check` | Exact Python checks, saved output, pytest with warnings as errors, audit of the manuscript, concordance, shipped Lean tree and definitional closure, then SHA-256 verification |
| `make pdf` | Three private pdfLaTeX passes, clean final log and byte equality with the review PDF |
| `sha256sum --strict --check SHA256SUMS` | Every shipped file except the manifest itself and `.github/` |
| `make sources` | Every file in `lean/` byte for byte against the pinned upstream Git objects, plus the changed-module set and upstream transcript |
| `make signatures` | Lean output for 40 theorem types, 26 definitions, the 299-constant closure and the module inventory against an existing compiled copy |
| `make replay` | Compile all 119 modules and the root from `lean/` in scratch space, replay all 120 with `leanchecker`, then compare every query output including the 40 axiom readouts |
| `make upstream` | The earlier focused check in a copy of the upstream build: recompile the five changed modules and rerun the upstream audit of its 410-module core |

The offline audit needs Python 3.10 or later, pytest, GNU Make, Bash, coreutils and Poppler. The verifier alone uses the Python standard library. The PDF was built with TeX Live 2023/Debian and the packages in the preamble. A different TeX or font installation may produce different bytes.

## Lean without the upstream repository

`make signatures` and `make replay` need only Lean 4.29.0-rc6 and a compiled copy of the pinned Mathlib. Two routes are supported.

1. In `lean/`, run `lake exe cache get` and then `lake build`. This fetches the pinned Mathlib and builds the 119 modules with Lake. Afterwards `make signatures` and `make replay` find `lean/.lake` by themselves.
2. Point `PACKAGES` at any Lake package directory that holds the compiled pinned Mathlib. `make replay` then compiles `lean/` module by module with plain `lean`, without Lake. This route was started for this package but stopped at 97 of 120 compiled modules by a time limit, so no completed replay is claimed. `make signatures` and `make sources` were run to completion. The Lake route was not run here, because the only compiled Mathlib on the build machine is shared with the upstream tree and Lake could write to it.

`make replay` does not rebuild or replay Mathlib. `make sources` and `make upstream` are the only targets that need the upstream worktree, located through `SPINE_ROOT` as described in the review guide. `JOBS` sets the number of parallel compilations, default 4. Several modules need about 6 GB of memory each.

## License

The package's own files (manuscript source, verification scripts, tests, Makefile) are released under the MIT License, see `LICENSE`. The manuscript text and PDF are additionally offered under CC BY 4.0 in the AIRR record. The Lean sources in `lean/` are extracted unchanged from the upstream project and remain under the GNU Affero General Public License v3.0, see `lean/LICENSE`.

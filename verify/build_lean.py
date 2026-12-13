#!/usr/bin/env python3
"""Write a Makefile that compiles the shipped Lean extract module by module.

Usage: build_lean.py LEAN_DIR > Makefile.  Rules follow the import lines, so
`make -j` elaborates every project module from source in dependency order.
"""
from pathlib import Path
import re
import sys


def graph(root):
    root = Path(root)
    deps, stack = {}, ["ChessboardPaper"]
    while stack:
        mod = stack.pop()
        if mod in deps:
            continue
        path = root / (mod.replace(".", "/") + ".lean")
        found = re.findall(r"^import\s+([\w.]+)\s*$", path.read_text(encoding="utf-8"), re.M)
        deps[mod] = [m for m in found if (root / (m.replace(".", "/") + ".lean")).is_file()]
        stack += deps[mod]
    return deps


def main():
    deps = graph(sys.argv[1])
    obj = lambda m: m.replace(".", "/") + ".olean"
    print("all: ChessboardPaper.olean\n")
    for mod in sorted(deps):
        src = mod.replace(".", "/") + ".lean"
        print(f"{obj(mod)}: {src} {' '.join(obj(d) for d in sorted(deps[mod]))}")
        print(f"\t@echo compiling {mod}\n\t@lean -o $@ $<\n")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check the held review evidence, optionally including pinned Git objects.

Without options every check uses only files of the package: the manuscript,
the shipped Lean sources in lean/, the printed types, the definitional
closure and the stored transcripts.  With --sources the shipped Lean files
are also compared byte for byte with the pinned upstream Git objects.
"""
import argparse
import csv
from functools import lru_cache
import hashlib
import os
from pathlib import Path
import re
import subprocess
import unicodedata

if __package__:
    from .verify_zero_float import examples
else:
    from verify_zero_float import examples

ROOT = Path(__file__).resolve().parents[1]
VER = ROOT / "verify"
SIG = VER / "signatures"
ORA = VER / "oracles"
DEF = VER / "definitions"
LEAN = ROOT / "lean"
PAGES = 24
EXAMPLE_PAGES = (15, 17)
ENTRY = "ChessboardPaper"
TEX = (ROOT / "paper/main.tex").read_text(encoding="utf-8")
PIN = (VER / "revisions.tsv").read_text().splitlines()
TREE, SHA, SUBTREE = PIN[0].split()
REPO = Path(os.environ.get("SPINE_ROOT", "/srv/work/pc-main/eriksson-prog-spine")) / TREE
AXIOMS = "[propext, Classical.choice, Quot.sound]"
MODULES = ["ChessboardAbstract", "ReflectionPositivityProduct", "BalabanChessboard",
           "BalabanReflection", "BalabanChessboardProof"]
FORBIDDEN = r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|extern|implemented_by)\b"
# Constants a reader needs in order to compare Theorems 19, 26-33 and 37-40 with the paper.
UNFOLDED = """YangMills.RG.Balaban.penalty YangMills.RG.Plaquette.radius YangMills.RG.blockMap
YangMills.RG.Balaban.base YangMills.RG.BalabanCubeBridge.cubeEqCost
YangMills.RG.BalabanCubeBridge.cubeFaceCost YangMills.RG.BalabanCubeBridge.totalEqCost
YangMills.RG.BalabanCubeBridge.siteFaces YangMills.RG.BalabanCubeBridge.planeFaces
YangMills.RG.BalabanCubeBridge.torusReflection YangMills.RG.BalabanCubeBridge.plRefl
YangMills.RG.BalabanCubeBridge.realize YangMills.RG.BalabanCubeBridge.Cell
YangMills.RG.Chessboard.reflPlus YangMills.RG.Chessboard.reflMinus YangMills.RG.Chessboard.diss
YangMills.RG.Plaquette.productLaw YangMills.RG.wilsonGibbsMeasure Sun.Flat Sun.Hex.R Sun.Hex.P
Sun.Hex.pairs Sun.Hex.defect Sun.Hex.equators Sun.Hex.faces Sun.Hex.Good Sun.Hex.SU""".split()


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sha(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "--no-optional-locks", "-C", REPO, *args])


@lru_cache(maxsize=None)
def pinned(path):
    return git("show", SHA + ":" + path).decode("utf-8").splitlines()


def pages():
    pdf = ROOT / "paper/main.pdf"
    log = (ROOT / "paper/main.log").read_text()
    require(f"Output written on main.pdf ({PAGES} pages" in log, "final pass")
    require(not re.search(r"Warning|Overfull|Underfull|Missing character|^!|Error:", log, re.M),
            "TeX diagnostics")
    info = subprocess.check_output(["pdfinfo", "-f", "1", "-l", str(PAGES), pdf], text=True)
    require(len(re.findall(r"^Page\s+\d+ size:.*\(A4\)", info, re.M)) == PAGES, "PDF format")
    require(re.search(r"^Author:[ \t]*Lluís Eriksson[ \t]*$", info, re.M), "author metadata")
    raw = subprocess.check_output(["pdftotext", "-layout", pdf, "-"], text=True)
    parts = [unicodedata.normalize("NFKC", x) for x in raw.split("\f") if x.strip()]
    require(len(parts) == PAGES and "??" not in raw, "PDF extraction")
    require("Lluís Eriksson, Östersund, Sweden, editor@airr.science" in parts[0], "author line")
    require("—" not in raw and not re.search(r"—|---|\\textemdash", TEX), "em dash")
    keys = re.findall(r"\\bibitem\{(\w+)\}", TEX)
    cited = set(",".join(re.findall(r"\\cite\{([^{}]+)\}", TEX)).split(","))
    require(len(keys) == 18 and set(keys) == cited and TEX.count(r"\doi{") == 17, "references")
    require(not re.search(r"Section~\d|Sections~\d", TEX), "hard-coded section number")
    abstract = TEX[TEX.index(r"\textbf{Abstract.}"):TEX.index(r"\topic{Why one quarter suffices}")]
    title = re.search(r"\\title\{([^{}]*)\}", TEX).group(1)
    require(not re.search(r"—|--", abstract + title), "dash in title or abstract")
    require("limitation" in abstract and "explicit hypothesis" in abstract, "abstract scope")
    references = " ".join(x for x in parts if re.search(r"^\s*\[1[0-8]?\]\s", x, re.M))
    for term in ("Osterwalder", "Seiler", "Menotti", "Pelissetto", "Fröhlich", "Israel", "Lieb",
                 "Simon", "Bałaban", "Moura", "Ullrich", "mathlib Community"):
        require(term in references, term)
    for term in ("SinglePlaneChessboard", "continuum limit", "Clay", "remain open",
                 "Status of the hypothesis", "expected to give", "leanchecker", "Availability",
                 "definitional closure"):
        require(term in " ".join(raw.split()), term)
    for page, (mesh, floor, choices) in zip(EXAMPLE_PAGES, examples(), strict=True):
        flat = "".join(parts[page-1].split())
        for value in (mesh, floor, floor+1):
            require(str(value) in flat, f"page {page} example {value}")
        if page == EXAMPLE_PAGES[0]:
            require(all(str(i) in flat for i in (choices, choices+1, 165888)), "rank three")
    return parts


def query_names(path, command):
    lines = path.read_text().splitlines()
    require(lines[:2] == ["import " + ENTRY, ""], path)
    names = [s.removeprefix(command+" ") for s in lines[2:]]
    require(all(line == command+" "+name and re.fullmatch(r"[\w.]+", name)
                for line, name in zip(lines[2:], names, strict=True)), path)
    require(len(names) == len(set(names)), "duplicate query")
    return names


def check_evidence(names):
    require(query_names(SIG / "chessboard.lean", "#check") == names, "type order")
    require(query_names(ORA / "theorems.lean", "#print axioms") == names, "axiom order")
    defs = query_names(SIG / "definitions.lean", "#print")
    text = (SIG / "definitions.txt").read_text()
    require(len(defs) == 26 and defs == re.findall(
        r"^(?:@\[reducible\] )?def ([\w.]+?)(?:\.\{.*?\})? :", text, re.M), "definitions")
    for fragment in ("(-(β / ↑n))", "δ ≤ YangMills.RG.Plaquette.radius",
                     "δ < YangMills.RG.Plaquette.radius", "128 * ↑n", "δ / √776",
                     "384 * ↑n * Real.log 96", "δ / √224", "96 * ↑n * Real.log 96"):
        require(fragment in text, fragment)
    core = (ORA / "core.txt").read_text().splitlines()
    expected = [f"Checked {d} declarations from {m} modules. Axioms [propext, Quot.sound, Classical.choice]"
                for d, m in ((490, 5), (14138, 410))]
    for i in (12, 3, 4, 10, 11, 15, 16, 17, 21, 22, 24, 25, 33):
        expected.append(f"'{names[i-1]}' depends on axioms: {AXIOMS}")
    require(core == expected, "core transcript")


def concordance(sources=False):
    pdf = pages()
    entries = re.findall(r"^\\result\{(\w+)\}\{([^{}]+)\}", TEX, re.M)
    headings = [(int(m), i) for i, page in enumerate(pdf, 1)
                for m in re.findall(r"^Theorem (\d+)\s", page, re.M)]
    types = (SIG / "chessboard.txt").read_text().splitlines()
    axioms = (ORA / "theorems.txt").read_text().splitlines()
    with (SIG / "concordance.tsv").open(encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    require(len(rows) == len(entries) == len(headings) == TEX.count(r"\result{") == 40,
            "forty statements")
    names = [row["declaration"] for row in rows]
    check_evidence(names)
    summary = check_lean(rows)
    report = []
    end = last = 0
    for i, (row, (stem, title), heading) in enumerate(zip(rows, entries, headings, strict=True), 1):
        name, file = row["declaration"], row["source"]
        page, line = int(row["page"]), int(row["line"])
        require(heading == (i, page) and str(i) == row["theorem"], f"PDF theorem {i}")
        require(title.replace("--", "–") + "." in " ".join(pdf[page-1].split()), title)
        require(name.split(".")[-1] == stem, stem)
        start, first = int(row["type_start"]), int(row["axiom_start"])
        require(start == end+1 and first == last+1, "discontinuous interval")
        end, last = int(row["type_end"]), int(row["axiom_end"])
        block = types[start-1:end]
        require(re.match(re.escape(name)+r"(\.\{|\s)", block[0]) and
                all(x.startswith(" ") for x in block[1:]), name)
        require(("SinglePlaneChessboard" in " ".join(block)) == (34 <= i <= 36),
                "conditional hypothesis "+name)
        readout = " ".join(" ".join(axioms[first-1:last]).split())
        require(readout == f"'{name}' depends on axioms: {AXIOMS}", name)
        code = (LEAN / file).read_text(encoding="utf-8").splitlines()
        require(re.match(r"^theorem "+stem+r"\b", code[line-1]), f"{file}:{line}")
        if sources:
            require(pinned(file) == code, "pinned "+file)
        report.append(f"| {i} | {page} | `{file}:{line}` | `{name}` "
                      f"| {start}–{end} | {first} |")
    require((end, last) == (len(types), len(axioms)), "unmapped evidence lines")
    return "\n".join(report), summary


def strip_comments(text):
    """Remove Lean line comments and nested block comments."""
    out, depth, i = [], 0, 0
    while i < len(text):
        pair = text[i:i+2]
        if pair == "/-":
            depth, i = depth+1, i+2
        elif pair == "-/" and depth:
            depth, i = depth-1, i+2
        elif depth:
            i += 1
        elif pair == "--":
            i = text.find("\n", i) if "\n" in text[i:] else len(text)
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "unterminated comment")
    return "".join(out)


def module_path(module):
    return module.replace(".", "/") + ".lean"


def check_lean(rows):
    """The shipped tree is import closed and matches the printed evidence."""
    names = [row["declaration"] for row in rows]
    imports, stack = {}, [ENTRY]
    while stack:
        module = stack.pop()
        if module in imports:
            continue
        text = (LEAN / module_path(module)).read_text(encoding="utf-8")
        found = re.findall(r"^import\s+([\w.]+)\s*$", strip_comments(text), re.M)
        require(all(m.split(".")[0] in ("YangMills", "Mathlib") for m in found), "import "+module)
        imports[module] = [m for m in found if m.startswith("YangMills.")]
        stack += imports[module]
        if module != ENTRY:
            require(not re.search(FORBIDDEN, strip_comments(text)), "forbidden token in "+module)
    shipped = sorted(str(p.relative_to(LEAN)) for p in LEAN.rglob("*.lean") if ".lake" not in p.parts)
    project = sorted(m for m in imports if m != ENTRY)
    require(shipped == sorted([module_path(m) for m in imports] + ["lakefile.lean"]), "import closure")
    declaring = list(dict.fromkeys(row["source"] for row in rows))
    require(imports[ENTRY] == [m[:-5].replace("/", ".") for m in declaring], "entry imports")
    require((len(project), len(declaring)) == (119, 16), "module counts")
    require((LEAN / "lean-toolchain").read_text().split() == [PIN[1].split()[0]], "toolchain pin")
    require(sha("lean/"+PIN[3].split()[0]) == PIN[3].split()[1], "manifest pin")
    require(PIN[2].split()[1] in (LEAN / "lakefile.lean").read_text(), "Mathlib pin")
    require("GNU AFFERO GENERAL PUBLIC LICENSE" in (LEAN / "LICENSE").read_text(), "license")

    inventory = (ORA / "modules.txt").read_text().splitlines()
    counts = dict(line.split() for line in inventory[1:])
    total = sum(map(int, counts.values()))
    require(inventory[0] == f"120 project modules, {total} declarations", "inventory total")
    require(list(counts) == sorted(project + [ENTRY]) and counts[ENTRY] == "0", "inventory")
    require((ORA / "kernel-replay.txt").read_text().splitlines() ==
            ["replaying "+m for m in counts], "kernel replay inventory")

    program = (DEF / "closure.lean").read_text(encoding="utf-8")
    require(program.startswith("import "+ENTRY+"\n"), "closure import")
    require(re.findall(r"^  ``([\w.]+),?$", program, re.M) == names, "closure roots")
    closure = (DEF / "closure.txt").read_text(encoding="utf-8")
    head = re.fullmatch(
        r"(\d+) project constants reachable from 40 statement types: (\d+) definitions, "
        r"(\d+) theorem statements, (\d+) inductive types, (\d+) constructors, (\d+) recursors, "
        r"0 opaque constants, 0 axioms\. The walk stopped at \d+ constants of Lean core, "
        r"Batteries and Mathlib\.", closure.splitlines()[0])
    require(head and int(head[1]) == sum(int(head[i]) for i in range(2, 7)), "closure header")
    paths = re.findall(r"^-- (YangMills/[\w/]+\.lean)$", closure, re.M)
    require(len(paths) == int(head[1]) and set(paths) <= set(shipped), "closure sources")
    kinds = r"(?:@\[[\w ]+\] )*(?:def|theorem|structure|class|inductive|constructor|recursor)"
    printed = re.findall(r"^-- YangMills/[\w/]+\.lean\n"+kinds+r" ([^\s:({\[]+?)(?:\.\{[^}]*\})?[\s:]",
                         closure, re.M)
    require(len(printed) == len(set(printed)) == int(head[1]), "closure entries")
    require(set(names) | set(UNFOLDED) <= set(printed), "closure coverage")
    require(len(re.findall(r"^theorem ", closure, re.M)) == int(head[3]), "closure theorems")
    for block in re.split(r"(?m)^(?=(?:@\[reducible\] )?def )", (SIG / "definitions.txt").read_text()):
        require(block in closure, "definition block "+block[:60])
    return [int(head[i]) for i in range(1, 7)], total


def check_sources():
    require(git("rev-parse", SHA+":YangMills").decode().strip() == SUBTREE, "Git subtree")
    require(git("show", SHA+":audits/FABLE_CHESSBOARD_AXIOMS.txt") ==
            (ORA / "core.txt").read_bytes(), "committed transcript")
    scope = git("diff", "--name-only", SHA+"^", SHA, "--", "YangMills").decode().splitlines()
    require(sorted("YangMills/RG/"+m+".lean" for m in MODULES) == sorted(scope), "module set")
    for path in scope:
        require(not re.search(FORBIDDEN, "\n".join(pinned(path))), path)
    count = 0
    for file in sorted(LEAN.rglob("*")):
        rel = str(file.relative_to(LEAN))
        if file.is_file() and ".lake" not in file.parts and rel not in ("lakefile.lean", ENTRY+".lean"):
            require(git("show", SHA+":"+rel) == file.read_bytes(), "pinned bytes "+rel)
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", action="store_true", help="compare paths with Git objects")
    args = parser.parse_args()
    table, (closure, declarations) = concordance(args.sources)
    notes = (ROOT / "READY_FOR_GEMINI_REVIEW.md").read_text()
    require(table in notes and SHA in notes and "ARR-2026-1WB4SZRASM92JBWR" in notes, "review map")
    for path in ("paper/main.pdf", "paper/main.tex", "verify/verify_zero_float.py",
                 "verify/signatures/chessboard.txt", "verify/signatures/concordance.tsv",
                 "verify/definitions/closure.txt", "verify/oracles/modules.txt"):
        require(sha(path) in notes, "review digest "+path)
    counts = "{} project constants: {} definitions, {} theorem statements, {} inductive types, {} constructors, {} recursor".format(*closure)
    require(counts.replace(" project constants:", " project constants,") in " ".join(notes.split()),
            "closure counts in review map")
    if args.sources:
        files = check_sources()
        print(f"{files} shipped Lean files, changed modules and upstream transcript match", SHA)
    print(f"{PAGES} clean A4 pages, 40 theorem signatures and axiom readouts, 26 definitions.")
    print(f"Import-closed lean/ tree of 119 modules, {declarations} declarations in the replay inventory.")
    print("Definitional closure:", counts + ", 0 axioms.")


if __name__ == "__main__":
    main()

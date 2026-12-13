# Polish changelog: response to the blind Fable 5.2 review

Source: `audits/fable_blind_review.json`. Verdict was MINOR_REVISION, 7/10, with no mathematical error and two unresolved material objections (UMO-1, UMO-2). Baseline for comparison: the pre-polish held archive `AIRR-4D-Chessboard-HELD.zip` (24 files, dated 2026-12-13 07:59), which still passes its own manifest. No separate `pre-polish` copy was made.

The polish pass (13:38 to 14:18 UTC) was stopped by its time limit before finalization. The section "Finalization pass" at the end records what was completed afterwards and corrects statements in this file that were written in advance of the work.

## The 40 verified statements are unchanged

- In `paper/main.tex`, all 40 `\result{...}{...}` headings and statement bodies are byte-identical to the baseline. Each block was extracted up to `\pf` and compared.
- `verify/signatures/chessboard.txt` (40 printed types), `verify/oracles/theorems.txt` (40 axiom readouts), `verify/signatures/definitions.txt` (26 definitions) and `verify/oracles/exact.txt` are byte-identical to the baseline.
- In `verify/signatures/concordance.tsv` only the `page` column changed, because the added text moved the theorems. Declarations, source files, source lines and evidence intervals are unchanged.
- No Lean source was modified. Apart from the two new build files, every file in `lean/` matches the pinned Git object byte for byte (`check_package.py --sources`).

## UMO-1: status of hypothesis (Full), citations and positioning

- **Abstract.** It now says that the quarter, and with it a factor four in both exponents, is a limitation of using site reflections alone. Link-bisecting reflections are classical at nonnegative coupling and are expected to reach the whole orientation. They are not formalized here, so the stronger estimate enters only as an explicit hypothesis. The abstract contains no em dash and no `--`.
- **Introduction ("Why one quarter suffices").** The quarter is presented explicitly as what site reflections can reach, not as the natural or optimal fraction. The text points forward to the section on full dissemination.
- **"Place in the literature"** has been rewritten:
  - Osterwalder–Seiler: reflection positivity at β ≥ 0 for hyperplanes between sites, which bisect links.
  - Seiler's monograph.
  - Menotti–Pelissetto: hyperplanes through sites.
  - Fröhlich–Lieb and Fröhlich–Israel–Lieb–Simon: chessboard estimates and Peierls arguments, for both kinds of reflection plane.
  - It states that no new positivity principle or chessboard method is claimed. The divisors 192n and 384n are said to record which reflections have been formalized, not a mathematical obstruction. At β ≥ 0 the classical argument is expected to give (Full) with 48n and 96n.
- **New paragraph "Status of the hypothesis"** in the section on full dissemination. It covers:
  - Why site mirrors preserve the transverse parities.
  - Which link mirror t ↦ 2m+1−t would exchange them.
  - That the events D(J) are gauge invariant, so OS/Seiler positivity applies to them at β ≥ 0.
  - That the standard chessboard argument is therefore expected to give (Full) for every β ≥ 0.
  - Exactly what is missing: the product factorization fails for links crossing the mirror, the argument has not been written out in these conventions (including L = 1), and it has not been formalized in Lean. Theorems 34–36 therefore stay conditional.
- **New bibliography entries (five):** Seiler, LNP 159 (1982); Menotti–Pelissetto, CMP 113 (1987); Fröhlich–Lieb, CMP 60 (1978); de Moura–Ullrich (Lean 4); the mathlib Community (Mathlib). There are now 18 references, all cited, 17 with a DOI. The 18th is the Clay problem description, which is cited by URL.
- `README.md` and `READY_FOR_GEMINI_REVIEW.md` (question 5) use the same wording.

## UMO-2: auditable concordance, shipped sources, replay, availability

- **Import-closed Lean sources are shipped in `lean/`:**
  - The 16 declaring modules and the 103 project modules they import, 119 in total, extracted unchanged from commit `609130b5555e93df70d0b0cadc14a9151b8dca24`.
  - The pinned `lean-toolchain` and `lake-manifest.json`, and the upstream AGPL-3.0 `LICENSE`.
  - Two new files that contain only imports and build configuration: the root module `ChessboardPaper.lean` and `lakefile.lean`.
- **Definitional closure is in `verify/definitions/`.** `closure.lean` walks from the 40 statement types through the type of every project constant and the body of every project definition, and stops at Lean core, Batteries and Mathlib. `closure.txt` prints the result:
  - 299 project constants: 176 definitions, 108 auxiliary theorem statements, 7 inductive types, 7 constructors and 1 recursor. There are 0 opaque constants and 0 axioms.
  - Each entry is tagged with its source file in `lean/`.
  - The closure includes every constant the reviewer listed as missing, for example `penalty`, `radius`, `blockMap`, `cubeEqCost`, `cubeFaceCost`, `totalEqCost`, `Sun.Flat`, `Sun.Hex.R/P/pairs/defect/equators/faces/Good/SU`, `torusReflection`, `plRefl`, `realize`, `Cell`, `reflPlus/reflMinus/diss`, `productLaw` and `wilsonGibbsMeasure`. `check_package.py` enforces this.
  - Each of the 26 earlier definition printouts reappears verbatim in the closure.
- **Kernel replay script for the whole tree (written, not run to completion, see Finalization pass).** `make replay` copies `lean/` to scratch space and compiles all 119 modules and the root with plain `lean`, using the generated `verify/build_lean.py` Makefile. It then runs `leanchecker` on all 120 modules (`verify/oracles/kernel-replay.txt`, `verify/oracles/modules.txt`, 3445 declarations). Finally it re-runs the type, definition, closure, inventory and axiom queries and requires byte equality. The earlier five-module check is kept as `make upstream`. The script no longer needs the upstream worktree except for `make sources` and `make upstream`.
- **Paper, "Formal statements":**
  - Explains the definitional closure, with its counts and examples (`penalty` = exp(−βδ²m/(8n)), `Sun.Hex.P` = 4N₀N₁N₂, the four paths in `cubeEqCost`).
  - Says that all 119 modules are shipped and describes the `leanchecker` replay script. (Corrected in the finalization pass to state that the full replay was not completed.)
  - States the limit explicitly: Mathlib is used in compiled form and is not replayed.
- **New paragraph "Availability"** in the paper. It lists the package contents and the license, says that only the pinned toolchain and Mathlib are needed from outside, and says that the persistent archive identifier and repository address are withheld for blind reading and not yet deposited.
- **Offline audit** (`verify/check_package.py`). It now checks:
  - The `lean/` tree is import-closed (119 modules, 16 declaring modules) and contains no forbidden tokens.
  - The toolchain, manifest and Mathlib pins.
  - The inventory and replay lists.
  - The closure header, its coverage and its source paths.
  - The new paper terms ("Status of the hypothesis", "Availability", "definitional closure", "leanchecker").

  Two new tests were added (comment stripping and import closure), for 41 in total.

## Fixes made in this pass

- `READY_FOR_GEMINI_REVIEW.md`:
  - Replaced a leftover `LAKE_STATUS` placeholder with the actual status. The Lake route (`lake exe cache get && lake build`) was not run, because the only compiled Mathlib on the machine is shared with the upstream tree.
  - Filled in the two missing digests (`@`) and refreshed the stale ones for `main.pdf`, `main.tex`, `concordance.tsv`, `closure.txt` and `modules.txt`.
- Rebuilt `paper/main.pdf` with three private pdfLaTeX passes. The PDF is byte-identical to the stored copy. `main.log` was refreshed and differs only in its timestamp line. The build has 24 A4 pages, 0 warnings, 0 overfull or underfull boxes, 0 missing characters, and no em dash anywhere in the source or PDF text.
- `SHA256SUMS` was **not** regenerated and the held ZIP was **not** rebuilt in this pass; an earlier draft of this file said otherwise. The manifest was regenerated in the finalization pass below. The ZIP was left as the pre-polish baseline and is superseded by the tagged public release.

## Checks run in this pass (2026-12-13)

`make replay` was started, reached 97 of 120 compiled modules and was killed with the session at 14:18 UTC (`polish/job.log`, `EXIT=124`). It produced no result, so no completed fresh build or `leanchecker` replay is claimed.

| Command | Result |
| --- | --- |
| `python3 -W error verify/verify_zero_float.py` | exit 0, output byte-identical to `verify/oracles/exact.txt` |
| `pytest -W error` | 41 passed |
| `make pdf` | PDF byte-identical, clean log |

`check_package.py --sources` and `sha256sum --check` were not recorded in this pass. Both blind re-audits (Gemini, Opus) later found that `check_package.py --sources` passed and that the stale manifest failed on 14 of 23 entries.

## Remaining limits, stated rather than fixed

- (Full) is neither proved nor formalized here. Theorems 34–36 stay conditional.
- Mathlib, Batteries and Lean core are not replayed with `leanchecker`.
- Theorem numbering, statements and constants stay exactly as verified. Two of the reviewer's non-material points were addressed by added exposition only: a motivation of the cube observable via H − 8W = Σ_Q (H_Q − 2F_Q) and its F_Q^{3/2} bound, and a remark that the conditional floor 1/224 is not sharp (1/194 suffices for N ≥ 2). The ambient-grid entropy and the presentation nits (all results labelled "Theorem", reused symbols) are unchanged.

## Finalization pass (2026-12-13, after the blind re-audits)

Both blind re-audits of the polished package (`audits/gemini_blind_review_v2.json`, 8.60/10; `audits/opus_blind_review_v2.json`, 7.50/10) found the 40 statements bit-exact and no mathematical or Lean error. Their material objections were all mechanical: stale `SHA256SUMS`, unfilled placeholders and inaccurate statements in this file, and an unsupported claim that the full replay completed. This pass closes them.

- **This file.** The three placeholders were replaced with what actually happened, and the inaccurate statements above were corrected: the baseline archive, the five new references, the added cube and 1/224 remarks, the manifest and ZIP, and the replay.
- **Replay claim withdrawn.** `READY_FOR_GEMINI_REVIEW.md`, `README.md` and the paper's "Formal statements" paragraph now state that the full `leanchecker` replay was started but not completed. What is claimed: `make sources` (all 122 shipped Lean files match the pinned Git objects), `make signatures` (40 types, 26 definitions, 299-constant closure and 120-module inventory reproduced byte for byte under Lean 4.29.0-rc6 against compiled pinned modules), and the committed Lean axiom readouts in `verify/oracles/theorems.txt`, each `[propext, Classical.choice, Quot.sound]`, which `check_package.py` checks against the concordance. Mathlib, Batteries and Lean core are not replayed.
- **Byline and availability.** `paper/main.tex` now has the line "Lluís Eriksson, Östersund, Sweden, editor@airr.science" and PDF author metadata. The "Availability" paragraph names the public repository and AIRR record `ARR-2026-1WB4SZRASM92JBWR` in place of the blind-reading placeholder. All 40 `\result` blocks up to `\pf` were extracted again and are byte-identical to the baseline. The PDF still has 24 A4 pages, every theorem is on the same page (concordance unchanged), the log has 0 warnings and 0 overfull or underfull boxes, and there is no em dash in the source or PDF text.
- **`check_package.py`.** The blind-metadata check (empty PDF author) became a check for the author metadata and byline. The review-hold check became a check for the AIRR identifier in the review guide. No mathematical or Lean check was changed.
- **`SHA256SUMS`** was regenerated over every shipped file: `lean/`, `verify/` (including `definitions/`, `oracles/`, `signatures/`, `tests/`), `paper/`, `polish/POLISH_CHANGELOG.md`, `README.md`, the review guide, `Makefile`, `pytest.ini` and `LICENSE`. It excludes only itself, `.github/`, `__pycache__`, `audits/`, prompts, job logs and the ZIP, none of which are shipped.

| Command (finalization pass) | Result |
| --- | --- |
| `python3 -W error verify/check_package.py --sources` | exit 0; 122 shipped Lean files match commit `609130b5555e93df70d0b0cadc14a9151b8dca24` |
| `python3 -W error verify/verify_zero_float.py` | exit 0, output byte-identical to `verify/oracles/exact.txt` |
| `pytest -W error` | 41 passed |
| `bash verify/replay_lean.sh signatures` | exit 0, run in this pass: `chessboard.txt`, `definitions.txt`, `closure.txt` and `modules.txt` matched byte for byte (Lean 4.29.0-rc6, compiled pinned upstream modules) |
| `sha256sum --strict --check SHA256SUMS` | all entries OK |
| pdfLaTeX, 3 passes | 24 pages, clean log |

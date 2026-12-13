# Review guide | published as AIRR record ARR-2026-1WB4SZRASM92JBWR

**Public release `v1.0.0` of https://github.com/lluiseriksson/chessboard-4d-wilson-lean4, archived as AIRR record `ARR-2026-1WB4SZRASM92JBWR` (https://airr.science/papers/ARR-2026-1WB4SZRASM92JBWR/). This guide was written for blind review and is kept as the reviewers saw it, apart from the finalization notes below.**

[Site reflections and the parity chessboard estimate on the four-dimensional torus](paper/main.pdf)  
Volume-independent Peierls bounds for the Wilson law in Lean 4  
24 A4 pages · 40 numbered statements · 18 references

The manuscript and PDF metadata carried no byline during blind review. The published version adds the line "Lluís Eriksson, Östersund, Sweden, editor@airr.science" and changes no numbered statement. This guide and the source evidence identify the project. The upstream commit records lluiseriksson as author and Claude Fable 5.2 as co-author. The mathematical text is an exposition of that formalization, including the earlier cube and Haar estimates it uses.

## Questions for review

1. **Pages 3–6.** Does the field-independent factor in the bare Wilson density cancel? Track the orientation reversal on normal links, the fixed tangential coordinates and the half weights of fixed plaquettes. The named Wilson positivity theorem concerns weighted event indicators before normalization. The general product theorem handles signed observables. The event Cauchy–Schwarz inequality is the ingredient used subsequently.
2. **Pages 7–9.** Check the extremal argument in the presence of zero weights. Each transverse copy uses both endpoints of a cell. In particular, verify the seam when the side is two and the final root of degree `(2L)^4`, even though a class has only `4L^4` faces. A plane is one orientation over all four base coordinates.
3. **Pages 10–12.** Compare against the entire partition function. With `m = 4L^4`, the squared comparison radius in units of `δ²` equals `1/(768 + 8/L^4)`. Check the largest of six orientations, the 96 choices per block and the direction of inclusion from a strict block witness to a closed face test.
4. **Pages 13–15 and 20–22.** Check the four-face product order, six paths, four equators and repeated incidence slots. The ceiling differs in even and odd rank. The intensive bound is one-sided and divides by the coarse volume `L^4`. Its expectation uses the actual pushforward. The rank-three threshold intervals are sufficient values and make no optimality claim.
5. **Pages 1–2 and 16–19.** Only Theorems 34–36 use `SinglePlaneChessboard`. The manuscript now states its status: link-bisecting reflection positivity at `β ≥ 0` is classical (Osterwalder–Seiler, Seiler), the full-plane estimate is expected to follow from it by the standard chessboard argument, and neither step is written out or formalized here, so both remain unproved in this work. Check that the abstract, the introduction and the section on full dissemination present the quarter as a limitation of site reflections. No multistep contraction, infinite-volume limit, weak-coupling remainder estimate, continuum construction, reconstruction or Clay mass gap solution follows. These problems remain OPEN.

## The two sets of constants

For the uniform face and block estimates take `L,n ≥ 1`, `δ > 0` and `β ≥ 0`. The intensive cube estimate additionally requires `n ≥ 2`. Reflection and parity dissemination themselves allow all real `β,δ`. Here `h(r) = 2 n² log(2 (floor(2n/r) + 1) + 1)`.

| Quantity | Proved by site reflections | With the extra full-plane hypothesis |
| --- | --- | --- |
| Disseminated cardinality | `4L^4` | `16L^4` |
| Sufficient face threshold | `128 n h(δ/√776)/δ²` | `32 n h(δ/√224)/δ²` |
| Block threshold | Max of face threshold and `384 n log(96)/δ²` | Max of face threshold and `96 n log(96)/δ²` |
| Exponent divisor for specified faces | `192n` | `48n` |
| Exponent divisor for specified blocks | `384n` | `96n` |
| Cube error per site | `16 C_n exp(-βδ²/(384n))` | `16 C_n exp(-βδ²/(96n))` |

The factor four compares exponent divisors. The threshold ratio also depends on the entropy radius. Neither argument treats the blocked law as another Wilson input.

## Four layers

1. **Formal proofs.** The [shipped Lean tree](lean/) supplies the proofs: the 16 modules declaring the 40 statements, the 103 further project modules they import, the [root module](lean/ChessboardPaper.lean), the pinned toolchain and Lake manifest and the upstream license. [Type requests](verify/signatures/chessboard.lean) and [full output](verify/signatures/chessboard.txt) retain every hypothesis. [Definition requests](verify/signatures/definitions.lean) and [their output](verify/signatures/definitions.txt) expose the signs, events, parity condition and thresholds. The [closure program](verify/definitions/closure.lean) and [its output](verify/definitions/closure.txt) unfold every project constant that the 40 types depend on, down to Lean core, Batteries and Mathlib: 299 project constants, 176 definitions, 108 theorem statements, 7 inductive types, 7 constructors, 1 recursor, and no axiom. Each entry names its source file in `lean/`.
2. **Mathematical exposition.** The [self-contained source](paper/main.tex), [PDF](paper/main.pdf) and [final pass log](paper/main.log) include the cube proof and bibliography. The final pass has zero warnings, missing characters, underfull or overfull boxes. The title and abstract contain no em dashes.
3. **Independent checks.** The [verifier](verify/verify_zero_float.py), [saved output](verify/oracles/exact.txt) and [tests](verify/tests/test_verify.py) check finite identities and numerical enclosures independently of Lean.
4. **Review evidence.** The [machine-readable concordance](verify/signatures/concordance.tsv), [axiom queries](verify/oracles/theorems.lean), [readouts](verify/oracles/theorems.txt), [upstream core audit](verify/oracles/core.txt), [module inventory](verify/oracles/modules.txt), [replay list](verify/oracles/kernel-replay.txt), [package audit](verify/check_package.py), [build rules](verify/build_lean.py), [reproduction script](verify/replay_lean.sh) and [manifest](SHA256SUMS) bind these copies together.

## Pinned inputs and checks performed

The [revision file](verify/revisions.tsv) records the source commit, Git tree and dependency pins. All source paths below refer to commit `609130b5555e93df70d0b0cadc14a9151b8dca24`, parent `a1e6d1d6eab2d19c489fe82907d467c71846e24f`. The `YangMills` subtree is `5c226f7b73ad29ff823ec767afdc24618b670212`.

- The package now carries its own Lean sources. `lean/` holds the 119 project modules in the import closure of the 16 declaring modules, extracted from the pinned commit without change, together with `lean-toolchain`, `lake-manifest.json` and the license. `lean/ChessboardPaper.lean` and `lean/lakefile.lean` are new and contain only imports and build configuration. `make sources` compares every other file with the pinned Git object. The upstream worktree is needed only for that comparison and for `make upstream`. Its default location is `/srv/work/pc-main/eriksson-prog-spine/fable-4d-chessboard`, and `SPINE_ROOT` selects another parent directory. No Lean source was modified.
- Lean 4.29.0-rc6 at `00659f8e6071d7e46131ed643bf8003b99b044e9` and Mathlib at `07642720480157414db592fa85b626dafb71355b` were used. The pinned Lake manifest has SHA-256 `1c72b465ab37a0418de6f82573c18bb0e79f9e0165e901fd9da0ddabecdb2611`. Set `LEAN_429_ROOT` for a toolchain outside the default elan directory and `PACKAGES` for the directory holding the compiled Mathlib.
- What was actually reproduced. `make signatures` ran under Lean 4.29.0-rc6 against a compiled copy of the pinned modules, and all 40 theorem types, the 26 definition printouts, the 299-constant closure and the [module inventory](verify/oracles/modules.txt) (120 modules, 3445 declarations) matched the retained files byte for byte. `make sources` matched every shipped Lean file with its pinned Git object. The 40 axiom readouts in [theorems.txt](verify/oracles/theorems.txt) are the committed output of Lean on the pinned build. Each lists just `propext`, `Classical.choice` and `Quot.sound`, and `check_package.py` checks them against the concordance.
- What was not completed. `make replay` (compile all 119 modules and the root from `lean/`, then run `leanchecker` on all 120) was started during the polish pass, reached 97 of 120 compiled modules and was stopped by the session time limit. No completed fresh build or `leanchecker` transcript is claimed. [kernel-replay.txt](verify/oracles/kernel-replay.txt) is the expected `leanchecker --verbose` output that `make replay` compares against, not a record of a completed run.
- Limits of the replay. Mathlib, Batteries and Lean core are used in compiled form and are not replayed. The modules were compiled with `lean` directly. The Lake file in `lean/` describes the same build for a reader who fetches Mathlib with `lake exe cache get`. That Lake route was not run for this package, because the only compiled Mathlib on the build machine is shared with the upstream tree and Lake could write to it.
- The earlier focused check is kept as `make upstream`. It recompiles the five modules changed in the pinned commit inside a copy of the upstream build, followed by `YangMillsCore.lean`, and reruns the original `audits/FABLE_CHESSBOARD_CHECK.lean`. Its output matches `audits/FABLE_CHESSBOARD_AXIOMS.txt`, retained as `verify/oracles/core.txt`, which covers 490 declarations in the five modules and 14,138 declarations in the 410 modules of the inclusive upstream core. These counts overlap. The 119 shipped modules are a subset of those 410.
- The definitional closure answers the question of what the printed types mean. The walk starts from the 40 types, passes through the type of every project constant and through the body of every project definition, and stops at constants declared outside the project. Proofs of auxiliary theorems are not unfolded. They cannot change the meaning of a statement. The offline audit checks that the closure covers all 40 declarations and the constants named in the blind review, that each of the 26 earlier printouts reappears verbatim, and that every entry points to a shipped file.
- The Python run reported `AST=(0,0,0)` for floating or complex literals, true division nodes and explicit floating or complex conversion calls. Integer square roots determine mesh floors. Rational atanh-series remainders enclose logarithms. The verifier uses no approximations to Haar integrals. On fine sides 2, 4 and 6 it checks all reflected face words and support, and on the corresponding cycles it enumerates all four-label patterns for its trace example and all bottom/top occupancy patterns. General bounds are established in Lean. All 41 tests passed under `pytest -W error` with Python 3.12.3 and pytest 9.2.0.
- Three pdfLaTeX passes on TeX Live 2023/Debian reproduce the published PDF byte for byte. See the [local commands](README.md) for reproduction. The offline checks verify the correspondence of headings, line addresses in the shipped sources and printed evidence. A mathematical comparison of the exposition with the formal expressions remains a task for review. The closure makes that comparison possible from the package alone.

## Theorem concordance

Each heading has one primary declaration. Numbers refer to printed headings, source locations to declaration starts, and type intervals to inclusive physical lines of [chessboard.txt](verify/signatures/chessboard.txt). The last column gives the first line of the corresponding entry in [theorems.txt](verify/oracles/theorems.txt). The TSV also records the last line of wrapped axiom readouts.

| Theorem | Page | Source and line | Qualified Lean declaration | Type lines | Axiom line |
| ---: | ---: | --- | --- | ---: | ---: |
| 1 | 3 | `YangMills/RG/BalabanWeight.lean:33` | `YangMills.RG.Balaban.gibbs_integral` | 1–8 | 1 |
| 2 | 4 | `YangMills/RG/ReflectionPositivityProduct.lean:89` | `YangMills.RG.ReflPos.Reflection.map_glue` | 9–14 | 2 |
| 3 | 4 | `YangMills/RG/ReflectionPositivityProduct.lean:179` | `YangMills.RG.ReflPos.Reflection.rp_nonneg` | 15–18 | 3 |
| 4 | 4 | `YangMills/RG/ReflectionPositivityProduct.lean:232` | `YangMills.RG.ReflPos.Reflection.rp_cs` | 19–25 | 4 |
| 5 | 5 | `YangMills/RG/BalabanReflection.lean:159` | `YangMills.RG.BalabanCubeBridge.sunHaar_inv` | 26–27 | 5 |
| 6 | 5 | `YangMills/RG/BalabanReflection.lean:316` | `YangMills.RG.BalabanCubeBridge.radius_hol_refl` | 28–34 | 6 |
| 7 | 5 | `YangMills/RG/BalabanReflection.lean:376` | `YangMills.RG.BalabanCubeBridge.plusW_add` | 35–39 | 7 |
| 8 | 6 | `YangMills/RG/BalabanReflection.lean:471` | `YangMills.RG.BalabanCubeBridge.density_factor` | 40–44 | 8 |
| 9 | 6 | `YangMills/RG/BalabanReflection.lean:594` | `YangMills.RG.BalabanCubeBridge.gibbs_bad_refl` | 45–55 | 9 |
| 10 | 6 | `YangMills/RG/BalabanReflection.lean:634` | `YangMills.RG.BalabanCubeBridge.wilson_reflection_positive` | 56–63 | 10 |
| 11 | 6 | `YangMills/RG/BalabanReflection.lean:620` | `YangMills.RG.BalabanCubeBridge.gibbs_reflection_cs` | 64–74 | 11 |
| 12 | 7 | `YangMills/RG/ChessboardAbstract.lean:276` | `YangMills.RG.Chessboard.chessboard` | 75–80 | 12 |
| 13 | 8 | `YangMills/RG/BalabanChessboardProof.lean:272` | `YangMills.RG.BalabanCubeBridge.pattern_cs` | 81–93 | 13 |
| 14 | 8 | `YangMills/RG/BalabanChessboardProof.lean:323` | `YangMills.RG.BalabanCubeBridge.realize_diss` | 94–99 | 14 |
| 15 | 8 | `YangMills/RG/BalabanChessboardProof.lean:345` | `YangMills.RG.BalabanCubeBridge.chess_dir` | 100–106 | 15 |
| 16 | 9 | `YangMills/RG/BalabanChessboardProof.lean:436` | `YangMills.RG.BalabanCubeBridge.chessboard_plane` | 107–112 | 16 |
| 17 | 9 | `YangMills/RG/BalabanChessboardProof.lean:489` | `YangMills.RG.BalabanCubeBridge.card_parityClass` | 113–114 | 17 |
| 18 | 10 | `YangMills/RG/BalabanHaar.lean:108` | `YangMills.RG.Balaban.haar_entropy` | 115–116 | 18 |
| 19 | 10 | `YangMills/RG/BalabanPeierls.lean:68` | `YangMills.RG.Balaban.peierls_faces` | 117–120 | 19 |
| 20 | 11 | `YangMills/RG/BalabanChessboardProof.lean:567` | `YangMills.RG.BalabanCubeBridge.threshold_parity_le` | 121–122 | 20 |
| 21 | 11 | `YangMills/RG/BalabanChessboardProof.lean:531` | `YangMills.RG.BalabanCubeBridge.uniform_peierls_plane` | 123–126 | 21 |
| 22 | 11 | `YangMills/RG/BalabanChessboardProof.lean:605` | `YangMills.RG.BalabanCubeBridge.uniform_peierls_faces` | 127–131 | 22 |
| 23 | 12 | `YangMills/RG/BalabanChessboard.lean:152` | `YangMills.RG.BalabanCubeBridge.card_selections` | 132–133 | 23 |
| 24 | 12 | `YangMills/RG/BalabanChessboardProof.lean:638` | `YangMills.RG.BalabanCubeBridge.uniform_peierls` | 134–137 | 24 |
| 25 | 12 | `YangMills/RG/BalabanChessboardProof.lean:653` | `YangMills.RG.BalabanCubeBridge.expected_blocks_le_uniform` | 138–142 | 25 |
| 26 | 13 | `YangMills/RG/BalabanCoarse.lean:70` | `YangMills.RG.Balaban.coarse_face_of_good` | 143–146 | 26 |
| 27 | 13 | `YangMills/RG/BalabanLatticeCube.lean:132` | `YangMills.RG.BalabanCubeBridge.sum_cubeFaceCost_eq` | 147–149 | 27 |
| 28 | 13 | `YangMills/RG/BalabanLatticeCube.lean:101` | `YangMills.RG.BalabanCubeBridge.badCubes_card_le` | 150–151 | 28 |
| 29 | 14 | `YangMills/RG/BalabanCubeBounds.lean:64` | `YangMills.RG.BalabanCubeBridge.good_coarseCube_shadow_le` | 152–157 | 29 |
| 30 | 14 | `YangMills/RG/BalabanCubeBounds.lean:81` | `YangMills.RG.BalabanCubeBridge.cubeShadow_le_ceiling` | 158–161 | 30 |
| 31 | 14 | `YangMills/RG/BalabanCubeBounds.lean:96` | `YangMills.RG.BalabanCubeBridge.blockMap_cubeShadow_pointwise` | 162–167 | 31 |
| 32 | 15 | `YangMills/RG/BalabanCubeExpectation.lean:25` | `YangMills.RG.BalabanCubeBridge.effectiveMeasure_cubeShadow_of_count` | 168–178 | 34 |
| 33 | 15 | `YangMills/RG/BalabanChessboardProof.lean:667` | `YangMills.RG.BalabanCubeBridge.intensive_cubeShadow` | 179–192 | 37 |
| 34 | 16 | `YangMills/RG/BalabanChessboard.lean:91` | `YangMills.RG.BalabanCubeBridge.uniform_peierls_faces_of_chessboard` | 193–198 | 38 |
| 35 | 16 | `YangMills/RG/BalabanChessboard.lean:180` | `YangMills.RG.BalabanCubeBridge.uniform_peierls_of_chessboard` | 199–203 | 41 |
| 36 | 16 | `YangMills/RG/BalabanCubeBridge.lean:20` | `YangMills.RG.BalabanCubeBridge.intensive_cubeShadow_of_chessboard` | 204–218 | 44 |
| 37 | 20 | `YangMills/RG/Sun/Special.lean:22` | `Sun.special_flat` | 219–220 | 47 |
| 38 | 21 | `YangMills/RG/Sun/Key.lean:115` | `Sun.Hex.key` | 221–221 | 48 |
| 39 | 22 | `YangMills/RG/Sun/Special.lean:40` | `Sun.Hex.special_bounds` | 222–225 | 49 |
| 40 | 22 | `YangMills/RG/Sun/Odd.lean:100` | `Sun.odd_gap` | 226–227 | 50 |

## Review copy digests

| File | SHA-256 |
| --- | --- |
| `paper/main.pdf` | `2d6b4559a12c0de70e3f7104d802016e5cf26cb8d026ddf0530b3d9606b39b2d` |
| `paper/main.tex` | `39af6c4d0bc209e77edcbef3d8b6eb4c560af52daa568e4aec180f8732f08f57` |
| `verify/verify_zero_float.py` | `b59a683c2772f62d9bd3652650e2c3df7285e7260213021b8e1941ab853ac4de` |
| `verify/signatures/chessboard.txt` | `8994bde3049d3e205640a2e3cbdb6e0eb2d07c781decac91bc8f11ae35ea6fea` |
| `verify/definitions/closure.txt` | `bad0ba75f145c37c0d17e83fd1c3346499e67d85070d3572ca896eeeabb90fa7` |
| `verify/oracles/modules.txt` | `d21475d8ce9225513b645e957d0653d9016bb3a6ac8b12da96410f13fc9772f7` |
| `verify/signatures/concordance.tsv` | `df7e696935c9ecc947c8f53be5a12ed8a8f3d4a0cdbae3a217a4f8bc4f793b68` |

The root manifest `SHA256SUMS` covers every shipped file, including this guide, `lean/`, `verify/definitions/` and the polish changelog. Only the manifest itself and the GitHub workflow are outside it.

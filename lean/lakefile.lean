import Lake
open Lake DSL

/-!
Import-closed extract of the pinned formalization: the 16 modules that
declare the 40 numbered statements of the paper and every project module
they import (119 modules), unchanged from the pinned commit recorded in
`verify/revisions.tsv`.  The package keeps its upstream name so that the
pinned `lake-manifest.json` applies verbatim.

    lake exe cache get && lake build
-/

package «YangMills» where

lean_lib «YangMills» where
  globs := #[.submodules `YangMills]

@[default_target]
lean_lib «ChessboardPaper» where

-- Mathlib is pinned to the exact commit resolved in `lake-manifest.json`.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "07642720480157414db592fa85b626dafb71355b"

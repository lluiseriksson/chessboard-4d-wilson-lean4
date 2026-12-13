import ChessboardPaper

/-! Inventory of the project modules in the import closure, with the number
of kernel declarations each contributes.  These are the modules replayed by
`leanchecker`. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut counts : Array Nat := Array.replicate names.size 0
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      counts := counts.modify i.toNat (· + 1)
  let mut rows : Array (Name × Nat) := #[]
  for i in [0:names.size] do
    if names[i]!.getRoot == `YangMills || names[i]! == `ChessboardPaper then
      rows := rows.push (names[i]!, counts[i]!)
  rows := rows.qsort fun a b => a.1.toString < b.1.toString
  let total := rows.foldl (fun s r => s + r.2) 0
  logInfo m!"{rows.size} project modules, {total} declarations"
  for (m, k) in rows do
    logInfo m!"{m} {k}"

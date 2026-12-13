import ChessboardPaper

/-!
Definitional closure of the 40 statement types.

Starting from the 40 declarations of the concordance, collect every constant
that occurs in a type, and continue through each constant declared in a
project module (module name under `YangMills`): through its type always, and
through its body when it is a definition, through its constructors when it is
an inductive type or structure.  Proof terms of theorems are not unfolded,
since they do not affect the meaning of a statement.  The walk stops at
constants declared in Lean core, Batteries or Mathlib.

Every project constant reached is printed in dependency order, preceded by
the path of its source file in `lean/`.  Definitions, structures, instances
and compiler-generated auxiliaries are shown with `#print`.  Theorems are
shown as statements.
-/

open Lean Elab Command Meta

def roots : Array Name := #[
  ``YangMills.RG.Balaban.gibbs_integral,
  ``YangMills.RG.ReflPos.Reflection.map_glue,
  ``YangMills.RG.ReflPos.Reflection.rp_nonneg,
  ``YangMills.RG.ReflPos.Reflection.rp_cs,
  ``YangMills.RG.BalabanCubeBridge.sunHaar_inv,
  ``YangMills.RG.BalabanCubeBridge.radius_hol_refl,
  ``YangMills.RG.BalabanCubeBridge.plusW_add,
  ``YangMills.RG.BalabanCubeBridge.density_factor,
  ``YangMills.RG.BalabanCubeBridge.gibbs_bad_refl,
  ``YangMills.RG.BalabanCubeBridge.wilson_reflection_positive,
  ``YangMills.RG.BalabanCubeBridge.gibbs_reflection_cs,
  ``YangMills.RG.Chessboard.chessboard,
  ``YangMills.RG.BalabanCubeBridge.pattern_cs,
  ``YangMills.RG.BalabanCubeBridge.realize_diss,
  ``YangMills.RG.BalabanCubeBridge.chess_dir,
  ``YangMills.RG.BalabanCubeBridge.chessboard_plane,
  ``YangMills.RG.BalabanCubeBridge.card_parityClass,
  ``YangMills.RG.Balaban.haar_entropy,
  ``YangMills.RG.Balaban.peierls_faces,
  ``YangMills.RG.BalabanCubeBridge.threshold_parity_le,
  ``YangMills.RG.BalabanCubeBridge.uniform_peierls_plane,
  ``YangMills.RG.BalabanCubeBridge.uniform_peierls_faces,
  ``YangMills.RG.BalabanCubeBridge.card_selections,
  ``YangMills.RG.BalabanCubeBridge.uniform_peierls,
  ``YangMills.RG.BalabanCubeBridge.expected_blocks_le_uniform,
  ``YangMills.RG.Balaban.coarse_face_of_good,
  ``YangMills.RG.BalabanCubeBridge.sum_cubeFaceCost_eq,
  ``YangMills.RG.BalabanCubeBridge.badCubes_card_le,
  ``YangMills.RG.BalabanCubeBridge.good_coarseCube_shadow_le,
  ``YangMills.RG.BalabanCubeBridge.cubeShadow_le_ceiling,
  ``YangMills.RG.BalabanCubeBridge.blockMap_cubeShadow_pointwise,
  ``YangMills.RG.BalabanCubeBridge.effectiveMeasure_cubeShadow_of_count,
  ``YangMills.RG.BalabanCubeBridge.intensive_cubeShadow,
  ``YangMills.RG.BalabanCubeBridge.uniform_peierls_faces_of_chessboard,
  ``YangMills.RG.BalabanCubeBridge.uniform_peierls_of_chessboard,
  ``YangMills.RG.BalabanCubeBridge.intensive_cubeShadow_of_chessboard,
  ``Sun.special_flat,
  ``Sun.Hex.key,
  ``Sun.Hex.special_bounds,
  ``Sun.odd_gap
]

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

def inProject (env : Environment) (c : Name) : Bool :=
  match moduleOf env c with
  | some m => m.getRoot == `YangMills
  | none => false

partial def visit (env : Environment) (c : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains c then return
  modify fun (seen, out) => (seen.insert c, out)
  unless inProject env c do return
  let some info := env.find? c | return
  let mut deps := info.type.getUsedConstants
  match info with
  | .defnInfo v => deps := deps ++ v.value.getUsedConstants
  | .opaqueInfo v => deps := deps ++ v.value.getUsedConstants
  | .inductInfo v => deps := deps ++ v.ctors.toArray
  | .ctorInfo v => deps := deps.push v.induct
  | _ => pure ()
  for d in deps do visit env d
  modify fun (seen, out) => (seen, out.push c)

run_cmd do
  let env ← getEnv
  let mut state : NameSet × Array Name := ({}, #[])
  for r in roots do
    unless inProject env r do throwError "{r} is not a project declaration"
    state := ((visit env r).run state).2
  let names := state.2
  let count (p : ConstantInfo → Bool) := (names.filter fun n => p ((env.find? n).get!)).size
  let external := (state.1.toList.filter fun n => !inProject env n).length
  logInfo m!"{names.size} project constants reachable from {roots.size} statement types: {
    count (· matches .defnInfo _)} definitions, {count (· matches .thmInfo _)} theorem statements, {
    count (· matches .inductInfo _)} inductive types, {count (· matches .ctorInfo _)} constructors, {
    count (· matches .recInfo _)} recursors, {count (· matches .opaqueInfo _)} opaque constants, {
    count (· matches .axiomInfo _)} axioms. The walk stopped at {external} constants of Lean core, Batteries and Mathlib."
  for n in names do
    let path := ((moduleOf env n).get!.toString.replace "." "/") ++ ".lean"
    logInfo m!"-- {path}"
    match (env.find? n).get! with
    | .thmInfo _ =>
      let sig ← liftTermElabM (PrettyPrinter.ppSignature n)
      logInfo m!"theorem {sig.fmt}"
    | _ => elabCommand (← `(#print $(mkIdent n):ident))

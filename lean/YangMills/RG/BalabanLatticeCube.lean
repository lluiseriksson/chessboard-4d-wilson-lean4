import YangMills.RG.BalabanDeficit
import YangMills.RG.Sun.Odd

/-! Oriented elementary three-cubes on the periodic four-torus. A cube
is indexed by its basepoint and the unique omitted axis. -/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset

abbrev ConcreteCube (N : ℕ) := FinBox 4 N × Fin 4
def ConcreteCube.ax {N : ℕ} (Q : ConcreteCube N) (r : Fin 3) : Fin 4 := Q.2.succAbove r

def cubeBlocks {L : ℕ} [NeZero L] (Q : ConcreteCube L) : Finset (FinBox 4 L) :=
  {Q.1, Q.1.shift (Q.ax 0), Q.1.shift (Q.ax 1), Q.1.shift (Q.ax 2)}

def badCubes {L : ℕ} [NeZero L] (B : Finset (FinBox 4 L)) : Finset (ConcreteCube L) :=
  univ.filter (fun Q => ¬ Disjoint (cubeBlocks Q) B)

/-- A positive link as an element of M4's unitary group. -/
def lk {N n : ℕ} [NeZero N] [NeZero n] (A : Config 4 N n) (x : FinBox 4 N) (i : Fin 4) :
    Sun.G (Fin n) := BlockMono.suToU n (A (⟨x, i, true⟩ : ConcreteEdge 4 N))

/-- Vertex 4X+2Y+Z with X = ax 0, Y = ax 1, Z = ax 2. -/
def latticeCube {N n : ℕ} [NeZero N] [NeZero n] (A : Config 4 N n) (Q : ConcreteCube N) :
    Sun.Cube (Fin n) :=
  let x := Q.1; let a := Q.ax 0; let b := Q.ax 1; let c := Q.ax 2
  { U01 := lk A x c,            U02 := lk A x b,            U04 := lk A x a
    U13 := lk A (x.shift c) b,  U15 := lk A (x.shift c) a
    U23 := lk A (x.shift b) c,  U26 := lk A (x.shift b) a
    U45 := lk A (x.shift a) c,  U46 := lk A (x.shift a) b
    U37 := lk A ((x.shift b).shift c) a
    U57 := lk A ((x.shift a).shift c) b
    U67 := lk A ((x.shift a).shift b) c }

theorem latticeCube_SU {N n : ℕ} [NeZero N] [NeZero n] (A : Config 4 N n) (Q : ConcreteCube N) :
    (latticeCube A Q).SU := by
  have h (x : FinBox 4 N) (i : Fin 4) : Sun.special (lk A x i) :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (A (⟨x,i,true⟩ : ConcreteEdge 4 N)).2).2
  simp only [Sun.Cube.SU, latticeCube, h, and_self]

def cubeFaceCost {N n : ℕ} [NeZero N] [NeZero n] (A : Config 4 N n) (Q : ConcreteCube N) : ℝ :=
  (latticeCube A Q).Sf / n
def cubeEqCost {N n : ℕ} [NeZero N] [NeZero n] (A : Config 4 N n) (Q : ConcreteCube N) : ℝ :=
  (latticeCube A Q).Sh / n
def totalEqCost (n : ℕ) {N : ℕ} [NeZero N] [NeZero n] (A : Config 4 N n) : ℝ :=
  ∑ Q : ConcreteCube N, cubeEqCost A Q
def cubeExcessCeiling (n : ℕ) : ℝ := if Even n then 2 else 1 + Real.cos (Real.pi / n)


variable {N n : ℕ} [NeZero N] [NeZero n]

theorem action_normalized (U : SU n) :
    Sun.action (BlockMono.suToU n U) / n = defect U := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Sun.action, Sun.dim, Fintype.card_fin, sub_div, div_self hn]
  rfl

theorem face_word (A : Config 4 N n) (x : FinBox 4 N) (i j : Fin 4) (h : i < j) :
    defect (plaquetteHolonomy A ⟨x,i,j,h⟩) =
      Sun.action (lk A x i * lk A (x.shift i) j *
        (lk A (x.shift j) i)⁻¹ * (lk A x j)⁻¹) / n := by
  rw [← action_normalized, BlockMono.plaquetteHolonomy_mk]
  simp only [map_mul, map_inv, lk]

omit [NeZero n] in
private theorem reverse_action (a b c d : Sun.G (Fin n)) :
    Sun.action (a*b*c⁻¹*d⁻¹) = Sun.action (d*c*b⁻¹*a⁻¹) := by
  rw [← Sun.action_inv]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- The six faces, in the order of `Sun.Cube.Sf` (three appear inverted; `action_inv`). -/
theorem cubeFaceCost_eq {N n : ℕ} [NeZero N] [NeZero n] (A : Config 4 N n) (Q : ConcreteCube N)
    (hab : Q.ax 0 < Q.ax 1) (hac : Q.ax 0 < Q.ax 2) (hbc : Q.ax 1 < Q.ax 2) :
    cubeFaceCost A Q
      = defect (plaquetteHolonomy A ⟨Q.1, Q.ax 0, Q.ax 1, hab⟩)
      + defect (plaquetteHolonomy A ⟨Q.1.shift (Q.ax 2), Q.ax 0, Q.ax 1, hab⟩)
      + defect (plaquetteHolonomy A ⟨Q.1, Q.ax 0, Q.ax 2, hac⟩)
      + defect (plaquetteHolonomy A ⟨Q.1.shift (Q.ax 1), Q.ax 0, Q.ax 2, hac⟩)
      + defect (plaquetteHolonomy A ⟨Q.1, Q.ax 1, Q.ax 2, hbc⟩)
      + defect (plaquetteHolonomy A ⟨Q.1.shift (Q.ax 0), Q.ax 1, Q.ax 2, hbc⟩) := by
  simp only [cubeFaceCost, Sun.Cube.Sf, latticeCube, add_div, face_word,
    FinBox.shift_comm Q.1 (Q.ax 2) (Q.ax 0) hac.ne',
    FinBox.shift_comm Q.1 (Q.ax 2) (Q.ax 1) hbc.ne',
    FinBox.shift_comm Q.1 (Q.ax 1) (Q.ax 0) hab.ne']
  rw [reverse_action (lk A Q.1 (Q.ax 1)) (lk A (Q.1.shift (Q.ax 1)) (Q.ax 0)),
    reverse_action (lk A (Q.1.shift (Q.ax 1)) (Q.ax 2)),
    reverse_action (lk A Q.1 (Q.ax 2))]

omit [NeZero N] in
theorem ax_lt (Q : ConcreteCube N) {i j : Fin 3} (h : i < j) :
    Q.ax i < Q.ax j := Fin.strictMono_succAbove _ h

/-- The possible bases for a cube of fixed orientation meeting a given
bad block. Coincidences on small tori only decrease this cardinality. -/
private def adjacent (q : ConcreteCube N) : Finset (ConcreteCube N) :=
  {q, (q.1.shiftBack (q.ax 0),q.2), (q.1.shiftBack (q.ax 1),q.2),
      (q.1.shiftBack (q.ax 2),q.2)}

theorem badCubes_card_le (B : Finset (FinBox 4 N)) :
    (badCubes B).card ≤ 16 * B.card := by
  let T := B ×ˢ (univ : Finset (Fin 4))
  have hs : badCubes B ⊆ T.biUnion adjacent := by
    rintro ⟨x,k⟩ h
    obtain ⟨y,hy,hB⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
    refine mem_biUnion.mpr ⟨(y,k), mem_product.mpr ⟨hB,mem_univ _⟩, ?_⟩
    simp only [cubeBlocks, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      simp [adjacent, ConcreteCube.ax, FinBox.shiftBack_shift]
  refine (card_le_card hs).trans ((card_biUnion_le_card_mul T adjacent 4
    (fun _ _ => card_le_four)).trans_eq ?_)
  simp [T]
  ring

private def pair (k : Fin 4) (i j : Fin 3) (h : i < j) : BlockMono.Plane 4 :=
  ⟨(k.succAbove i, k.succAbove j), Fin.strictMono_succAbove k h⟩

/-- Each plane occurs for two choices of the omitted axis. -/
private theorem sum_pairs (f : BlockMono.Plane 4 → ℝ) :
    (∑ k : Fin 4, (f (pair k 0 1 (by decide)) + f (pair k 0 2 (by decide)) +
        f (pair k 1 2 (by decide)))) = 2 * ∑ π, f π := by
  have he : (univ : Finset (BlockMono.Plane 4)) =
    {⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(0,3), by decide⟩,
     ⟨(1,2), by decide⟩, ⟨(1,3), by decide⟩, ⟨(2,3), by decide⟩} := by decide
  rw [Fin.sum_univ_four, he]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring!

/-- Incidence counts slots with multiplicity, including at side one. -/
theorem sum_cubeFaceCost_eq (A : Config 4 N n) :
    ∑ Q : ConcreteCube N, cubeFaceCost A Q = 4 * BlockMono.totalWilsonCost n A := by
  let f (π : BlockMono.Plane 4) (x : FinBox 4 N) :=
    defect (plaquetteHolonomy A ⟨x,π.1.1,π.1.2,π.2⟩)
  let F (π : BlockMono.Plane 4) := ∑ x, f π x
  have he (k : Fin 4) : (∑ x : FinBox 4 N, cubeFaceCost A (x,k)) =
      2 * (F (pair k 0 1 (by decide)) + F (pair k 0 2 (by decide)) +
        F (pair k 1 2 (by decide))) := by
    let a := k.succAbove 0
    let b := k.succAbove 1
    let c := k.succAbove 2
    let u := f (pair k 0 1 (by decide))
    let v := f (pair k 0 2 (by decide))
    let w := f (pair k 1 2 (by decide))
    have hx (x : FinBox 4 N) : cubeFaceCost A (x,k) =
        u x + u (x.shift c) + v x + v (x.shift b) + w x + w (x.shift a) :=
      cubeFaceCost_eq A (x,k) (ax_lt _ (by decide)) (ax_lt _ (by decide)) (ax_lt _ (by decide))
    simp only [hx, sum_add_distrib, FinBox.sum_shift]
    change (∑ x, u x) + (∑ x, u x) + (∑ x, v x) + (∑ x, v x) + (∑ x, w x) +
      (∑ x, w x) = 2 * ((∑ x, u x) + (∑ x, v x) + (∑ x, w x))
    ring
  have ht : BlockMono.totalWilsonCost n A = ∑ π, F π :=
    BlockMono.sum_plaquette (fun p : ConcretePlaquette 4 N => defect (plaquetteHolonomy A p))
  rw [Fintype.sum_prod_type, sum_comm, ht]
  simp_rw [he, ← mul_sum, sum_pairs]
  ring

end YangMills.RG.BalabanCubeBridge

import YangMills.RG.BalabanTranslation
import YangMills.RG.BalabanCoarse

/-! The local Wilson cost difference has a sum-of-squares expression
in the simultaneous axial gauge. Only the original links occur in
the continuous observable used for integration. -/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset
open scoped Matrix.Norms.Frobenius

/-- Gauge-invariant 2x2 block deficit: no axial gauge in the definition. -/
def blockDeficit {L n : ℕ} [NeZero L] [NeZero n]
    (A : Config 4 (2 * L) n) (p : ConcretePlaquette 4 L) : ℝ :=
  4 * (defect (plaquetteHolonomy A (BlockMono.fineP00 p))
      + defect (plaquetteHolonomy A (BlockMono.fineP10 p))
      + defect (plaquetteHolonomy A (BlockMono.fineP01 p))
      + defect (plaquetteHolonomy A (BlockMono.fineP11 p)))
    - defect (plaquetteHolonomy (blockMap L A) p)

/-- The explicit sum-of-squares form in the axial gauge. -/
def axialDeficit2x2 {L n : ℕ} [NeZero L] [NeZero n]
    (A : Config 4 (2 * L) n) (p : ConcretePlaquette 4 L) : ℝ :=
  let P00 := plaquetteHolonomy (fixed A) (BlockMono.fineP00 p)
  let P10 := plaquetteHolonomy (fixed A) (BlockMono.fineP10 p)
  let P01 := plaquetteHolonomy (fixed A) (BlockMono.fineP01 p)
  let P11 := plaquetteHolonomy (fixed A) (BlockMono.fineP11 p)
  ((1 / 2) * BlockMono.hsSq (2 • (P10 * P11).1 - (P10 * P11 * P00 * P01).1 - 1)
    + BlockMono.hsSq (2 • P10.1 - (P10 * P11).1 - 1)
    + BlockMono.hsSq (2 • P01.1 - (P00 * P01).1 - 1)) / (n : ℝ)

variable {L n : ℕ} [NeZero L] [NeZero n]

omit [NeZero n] in
/-- Lemma 1. Identify R6's children with the four subfaces of BlockMono. -/
theorem axial_plaquetteHolonomy_blockMap
    (A : Config 4 (2 * L) n) (p : ConcretePlaquette 4 L) :
    plaquetteHolonomy (blockMap L A) p
      = plaquetteHolonomy (fixed A) (BlockMono.fineP10 p)
        * plaquetteHolonomy (fixed A) (BlockMono.fineP11 p)
        * plaquetteHolonomy (fixed A) (BlockMono.fineP00 p)
        * plaquetteHolonomy (fixed A) (BlockMono.fineP01 p) := by
  obtain ⟨h0,h1,h2,h3⟩ := child_sites p
  have he (ij : Fin 2 × Fin 2) : child (p,ij) = BlockMono.plaqAt (child (p,ij)).site p := rfl
  rw [Balaban.axial_plaquetteHolonomy_blockMap,
    he (1,0), he (1,1), he (0,0), he (0,1), h0,h1,h2,h3]
  rfl

theorem defect_eq_plaquetteCost (U : SU n) : defect U = BlockMono.plaquetteCost n U := rfl

private theorem deficit_S1 (u a b v : SU n) :
    4 * (defect u + defect a + defect b + defect v) - defect (a * v * u * b) =
    ((1 / 2) * BlockMono.hsSq (2 • (a * v).1 - (a * v * u * b).1 - 1)
      + BlockMono.hsSq (2 • a.1 - (a * v).1 - 1)
      + BlockMono.hsSq (2 • b.1 - (u * b).1 - 1)) / (n : ℝ) := by
  let f := BlockMono.suToU n
  have h := BlockMono.unitary_2x2_parallelogram_S1 (f a) (f b) (f a * f v) (f u * f b)
  rw [show f a * (f a * f v)⁻¹ = f a * (f v)⁻¹ * (f a)⁻¹ by group,
    BlockMono.cost_conj, BlockMono.cost_inv, show f b * (f u * f b)⁻¹ = (f u)⁻¹ by group,
    BlockMono.cost_inv, ← mul_assoc (f a * f v) (f u) (f b)] at h
  rw [show defect u + defect a + defect b + defect v =
    defect a + defect b + defect v + defect u by ring]
  exact h

theorem blockDeficit_eq_axial (A : Config 4 (2 * L) n) (p : ConcretePlaquette 4 L) :
    blockDeficit A p = axialDeficit2x2 A p := by
  have hf (q : ConcretePlaquette 4 (2 * L)) :
      defect (plaquetteHolonomy A q) = defect (plaquetteHolonomy (fixed A) q) := by
    rw [defect_eq, defect_eq, fixed_radius]
  rw [blockDeficit, axial_plaquetteHolonomy_blockMap, hf, hf, hf, hf]
  exact deficit_S1 _ _ _ _

theorem blockDeficit_nonneg (A : Config 4 (2 * L) n) (p : ConcretePlaquette 4 L) :
    0 ≤ blockDeficit A p := by
  rw [blockDeficit_eq_axial]
  exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num)
    (BlockMono.hsSq_nonneg _)) (BlockMono.hsSq_nonneg _)) (BlockMono.hsSq_nonneg _))
    (Nat.cast_nonneg _)

theorem continuous_face (p : ConcretePlaquette 4 L) :
    Continuous (fun x : Links 4 L n => defect (plaquetteHolonomy (gaugeConfigEquiv x) p)) := by
  apply (BlockMono.continuous_plaquetteCost n).comp
    (f := fun x : Links 4 L n => plaquetteHolonomy (gaugeConfigEquiv x) p)
  simp only [links_hol]
  fun_prop

theorem continuous_blockDeficit (p : ConcretePlaquette 4 L) :
    Continuous (fun x : Links 4 (2 * L) n => blockDeficit (gaugeConfigEquiv x) p) := by
  unfold blockDeficit
  refine (continuous_const.mul ((((continuous_face _).add (continuous_face _)).add
    (continuous_face _)).add (continuous_face _))).sub ?_
  simp_rw [blockMap_gaugeConfigEquiv]
  exact (continuous_face p).comp (f := fun x : Links 4 (2 * L) n =>
    fun e : PosEdge 4 L => x (fineEdgeAPos e) * x (fineEdgeBPos e)) (by fun_prop)

/-- A good block bounds all four child radii, even at a seam. -/
theorem coarse_face_of_good {δ : ℝ}
    (A : Config 4 (2 * L) n) (p : ConcretePlaquette 4 L) (hg : Good A δ p.site) :
    defect (plaquetteHolonomy (blockMap L A) p) ≤ 8 * δ ^ 2 / n := by
  rw [defect_eq]
  have hr : 0 ≤ radius (plaquetteHolonomy (blockMap L A) p) := norm_nonneg _
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hr (Balaban.coarse_face_of_good p hg) 2)
    (show (0:ℝ) ≤ 2*n by positivity)).trans_eq ?_
  ring

/-- The excitation has two nontrivial opposite fine faces and trivial
coarse holonomy. The calculation allows a single periodic block. -/
theorem excited_blockDeficit (U : SU n) :
    blockDeficit (gaugeConfigEquiv (excited L U))
      (⟨0, 0, 1, by decide⟩ : ConcretePlaquette 4 L) = 8 * defect U := by
  let A := gaugeConfigEquiv (excited L U)
  have he (x : FinBox 4 (2*L)) (i : Fin 4) :
      A (⟨x,i,true⟩ : ConcreteEdge 4 (2*L)) =
        if i = 0 ∧ offset x = ∅ then U else 1 := rfl
  have h1 (y : FinBox 4 L) (i : Fin 4) :
      (coarseSiteEmbed y).shift i = corner y (insert i ∅) := by
    rw [corner_insert y (notMem_empty _), corner_empty]
  have h2 (y : FinBox 4 L) :
      (corner y (insert (0 : Fin 4) ∅)).shift 1 = corner y (insert (1 : Fin 4) (insert (0 : Fin 4) ∅)) :=
    (corner_insert y (by decide : (1 : Fin 4) ∉ insert (0 : Fin 4) ∅)).symm
  have hc (y : FinBox 4 L) (i : Fin 4) :
      blockMap L A (⟨y,i,true⟩ : ConcreteEdge 4 L) = if i = 0 then U else 1 := by
    rw [blockMap_apply_pos, fineEdgeA, fineEdgeB, he, he, h1, ← corner_empty]
    simp [offset_corner]
  have hf (x : FinBox 4 (2*L)) :
      plaquetteHolonomy A ⟨x,0,1,by decide⟩ =
        (if offset x = ∅ then U else 1) * (if offset (x.shift 1) = ∅ then U else 1)⁻¹ := by
    rw [BlockMono.plaquetteHolonomy_mk]
    simp [he]
  have ho (y : FinBox 4 L) : offset (coarseSiteEmbed y) = ∅ := by
    rw [← corner_empty, offset_corner]
  have hi : defect (1 : SU n) = 0 := BlockMono.plaquetteCost_one n
  have hu : defect U⁻¹ = defect U := by rw [defect_eq, defect_eq, radius_inv]
  change blockDeficit A _ = _
  rw [blockDeficit, BlockMono.plaquetteHolonomy_mk (blockMap L A)]
  simp only [BlockMono.fineP00, BlockMono.fineP10, BlockMono.fineP01, BlockMono.fineP11,
    BlockMono.plaqAt, hf, hc, h1, h2, corner_cross _ (notMem_empty (1 : Fin 4)),
    corner_cross _ (by decide : (1 : Fin 4) ∉ insert (0 : Fin 4) ∅), ho, offset_corner]
  simp [hi, hu]
  ring

end YangMills.RG.BalabanCubeBridge

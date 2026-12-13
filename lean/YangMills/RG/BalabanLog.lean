import YangMills.RG.BalabanDiagonal

/-!
# Uniqueness and continuity of the small-field coordinate

Restrict the unitary principal argument to SU(n). Its Hermitian value
generates the Lie algebra logarithm by multiplication by i. The branch
cut is excluded using the operator norm, bounded by the Frobenius norm.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Matrix Plaquette Real
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n]

local instance : CStarAlgebra (Mat n) where

def asUnitary (U : SU n) : unitary (Mat n) := ⟨U.val,U.property.1⟩

def generator (U : SU n) : Mat n := (Unitary.argSelfAdjoint (asUnitary U)).val

omit [NeZero n] in
theorem generator_continuous : ContinuousOn (generator (n:=n)) (ball n 2) := by
  have hh : Continuous (asUnitary (n:=n)) :=
    continuous_subtype_val.subtype_mk (fun U : SU n => U.property.1)
  have hm : Set.MapsTo (asUnitary (n:=n)) (ball n 2) (Metric.ball 1 2) := by
    intro U hU
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact lt_of_le_of_lt (op_le_frob (U.val - 1)) hU
  exact continuous_subtype_val.comp_continuousOn
    (Unitary.continuousOn_argSelfAdjoint.comp hh.continuousOn hm)

omit [NeZero n] in
theorem sector_opnorm {H : Mat n} (h : H.IsHermitian) (ha : ∀ i, |h.eigenvalues i| ≤ π) :
    ‖H‖ ≤ π := by
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg pi_pos.le]
  simpa using ha

omit [NeZero n] in
theorem Chart.eq_generator {U : SU n} {H : Mat n} (hc : Chart U H) (hu : radius U < 2) :
    H = generator U := by
  obtain ⟨h,hs,_,he⟩ := hc
  let x : selfAdjoint (Mat n) := ⟨H,h⟩
  have hex : selfAdjoint.expUnitary x = asUnitary U := Subtype.ext he
  have hp : ‖x‖ ≤ π := sector_opnorm h hs
  have hlt : ‖x‖ < π := by
    refine lt_of_le_of_ne hp ?_
    intro hπ
    have hh := selfAdjoint.norm_sq_expUnitary_sub_one hp
    rw [hex] at hh
    change ‖(asUnitary U).val - 1‖^2 = 2 * (1 - cos ‖x‖) at hh
    rw [hπ, cos_pi] at hh
    have hi : ‖(asUnitary U).val - 1‖ < 2 := (op_le_frob _).trans_lt hu
    linarith [pow_lt_pow_left₀ hi (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)]
  have heq := argSelfAdjoint_expUnitary hlt
  rw [hex] at heq
  exact congrArg Subtype.val heq.symm

theorem unique_chart {U : SU n} {δ : ℝ} (hu : radius U ≤ δ) (hd : δ < 2)
    (hw : (n : ℝ)*δ^2 < 16) : ∃! H, Chart U H := by
  obtain ⟨H,h⟩ := chart_exists hu hd hw
  have hlt := hu.trans_lt hd
  exact ⟨generator U, (h.eq_generator hlt) ▸ h, fun _ hc => hc.eq_generator hlt⟩

end YangMills.RG.Balaban

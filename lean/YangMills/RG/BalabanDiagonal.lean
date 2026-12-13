import YangMills.RG.BalabanChart

/-!
# The branch for the sharpness statements and diagonal witnesses

On the traceless principal branch we may drop the sufficient condition
n δ² < 16 used for existence on an entire ball. Explicit diagonal
coordinates realize any zero-sum real list of angles in the sector.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Matrix Plaquette Real NormedSpace
open scoped Matrix.Norms.Frobenius
variable {n : ℕ} [NeZero n]

/-- H is the Hermitian generator, so X = iH is the Lie algebra coordinate. -/
def Chart (U : SU n) (H : Mat n) : Prop :=
  ∃ h : H.IsHermitian, (∀ i, |h.eigenvalues i| ≤ π) ∧
    (Complex.I • H).trace = 0 ∧ NormedSpace.exp (Complex.I • H) = U.val

theorem chart_exists {U : SU n} {δ : ℝ} (hu : radius U ≤ δ) (hd : δ < 2)
    (hw : (n : ℝ) * δ^2 < 16) : ∃ H, Chart U H := by
  obtain ⟨H,h,hs,_,_,ht,he,_⟩ := small_chart U hu hd hw
  exact ⟨H,h,fun i => (hs i).trans (arccos_le_pi _),ht,he⟩

section
open scoped Matrix.Norms.L2Operator

def diagGen (a : Fin n → ℝ) : Mat n := diagonal (fun i => (a i : ℂ))

omit [NeZero n] in
theorem diag_herm (a : Fin n → ℝ) : (diagGen a).IsHermitian := by
  change (diagonal _)ᴴ = diagonal _
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem diag_angles (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ π) (i : Fin n) :
    |(diag_herm a).eigenvalues i| ≤ π := by
  refine (eigen_le (diag_herm a) i).trans ?_
  rw [diagGen, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg pi_pos.le]
  simpa using ha

end
open scoped Matrix.Norms.Frobenius

theorem principal_bounds {U : SU n} {H : Mat n} (hc : Chart U H) {δ : ℝ}
    (hu : radius U ≤ δ) :
    factor (cap δ) * ‖Complex.I • H‖^2 / (2*n) ≤ defect U ∧
    defect U ≤ ‖Complex.I • H‖^2 / (2*n) := by
  obtain ⟨h,hs,_,he⟩ := hc
  apply sector_bounds h he _ (arccos_le_pi _)
  intro i
  have hh := chart_identity h he
  simp_rw [← chord_exact] at hh
  have hi : 2 * (1 - cos (h.eigenvalues i)) ≤ δ^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (show 0 ≤ radius U from norm_nonneg _) hu 2)
    rw [hh]
    exact Finset.single_le_sum (f:=fun i => 2 * (1 - cos (h.eigenvalues i)))
      (fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))) (Finset.mem_univ _)
  calc
    _ = arccos (cos (h.eigenvalues i)) := by
      rw [← cos_abs, arccos_cos (abs_nonneg _) (hs i)]
    _ ≤ _ := arccos_le_arccos (by linarith : 1 - δ^2/2 ≤ cos (h.eigenvalues i))

omit [NeZero n] in
theorem diag_norm (a : Fin n → ℝ) : ‖Complex.I • diagGen a‖^2 = ∑ i, a i^2 := by
  rw [norm_smul, Complex.norm_I, one_mul, frobenius_sq, (diag_herm a).eq,
    diagGen, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  simp [sq]

omit [NeZero n] in
theorem diag_action (a : Fin n → ℝ) :
    (n:ℝ) - (NormedSpace.exp (Complex.I • diagGen a)).trace.re =
      ∑ i, (1 - cos (a i)) := by
  let d := fun i => (a i : ℂ) * Complex.I
  have hd : Complex.I • diagGen a = diagonal d := by
    rw [diagGen, ← diagonal_smul]
    exact congrArg diagonal (funext fun i => mul_comm Complex.I (a i : ℂ))
  have e (i : Fin n) : NormedSpace.exp d i = Complex.exp (d i) :=
    (map_exp (Pi.evalRingHom (fun _ : Fin n => ℂ) i) (continuous_apply i) d).trans
      (congrFun Complex.exp_eq_exp_ℂ (d i)).symm
  rw [hd, Matrix.exp_diagonal, trace_diagonal, Complex.re_sum, Finset.sum_sub_distrib]
  simp [e, d, Complex.exp_ofReal_mul_I_re]

theorem realize (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ π) (hz : ∑ i, a i = 0) :
    ∃ U : SU n, Chart U (diagGen a) ∧ radius U ^ 2 = ∑ i, 2 * (1 - cos (a i)) := by
  have ht : (Complex.I • diagGen a).trace = 0 := by
    rw [trace_smul, diagGen, trace_diagonal, ← Complex.ofReal_sum, hz, Complex.ofReal_zero,
      smul_zero]
  have hm := exp_mem_SU _ (skew_I (diag_herm a)) ht 1
  rw [show (1:ℝ) • (Complex.I • diagGen a) = Complex.I • diagGen a from one_smul ℝ _] at hm
  let U : SU n := ⟨_,hm⟩
  have hh : radius U ^ 2 / 2 = ∑ i, (1 - cos (a i)) := (cost_eq U).symm.trans (diag_action a)
  refine ⟨U,⟨diag_herm a,diag_angles a ha,ht,rfl⟩,?_⟩
  rw [← Finset.mul_sum]
  linarith

end YangMills.RG.Balaban

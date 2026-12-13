import YangMills.RG.BalabanSpectral
import YangMills.RG.BalabanAngles

/-!
# Small Wilson plaquettes in su(n)

For ‖U-I‖_F ≤ δ < 2 the principal angles lie in the sector bounded by
cap δ. The extra condition n δ² < 16 ensures the principal logarithm
has trace zero. The normalization is 1 - Re tr(U)/n.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette Matrix Real
open scoped Matrix.Norms.Frobenius
variable {n : ℕ} [NeZero n]

def defect (U : SU n) : ℝ := 1 - fundamentalObservable n U / n

theorem defect_eq (U : SU n) : defect U = radius U ^ 2 / (2*n) := by
  have h : (n : ℝ) - fundamentalObservable n U = radius U ^ 2 / 2 := cost_eq U
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold defect
  field_simp
  linarith

/-- Exact, mode-by-mode quadratic form, including zero modes. -/
theorem chart_identity {U : SU n} {H : Mat n} (h : H.IsHermitian)
    (he : NormedSpace.exp (Complex.I • H) = U.val) :
    radius U ^ 2 = ∑ i, factor (h.eigenvalues i) * (h.eigenvalues i)^2 := by
  have hh := angle_energy h
  rw [he] at hh
  have hc : radius U ^ 2 / 2 = ∑ i, (1 - cos (h.eigenvalues i)) :=
    (cost_eq U).symm.trans hh
  simp_rw [← chord_exact, ← Finset.mul_sum]
  linarith

theorem sector_bounds {U : SU n} {H : Mat n} (h : H.IsHermitian)
    (he : NormedSpace.exp (Complex.I • H) = U.val) {a : ℝ}
    (hs : ∀ i, |h.eigenvalues i| ≤ a) (ha : a ≤ π) :
    factor a * ‖Complex.I • H‖^2 / (2*n) ≤ defect U ∧
    defect U ≤ ‖Complex.I • H‖^2 / (2*n) := by
  rw [defect_eq, chart_identity h he, angle_norm h, Finset.mul_sum]
  simp_rw [← chord_exact]
  constructor
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => (chord_bounds (hs i) ha).1) (by positivity)
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => (chord_bounds (hs i) ha).2) (by positivity)

/-- Each group element in the indicated ball has actual Lie algebra
coordinates, with no supplied logarithm or spectral hypothesis. -/
theorem small_chart (U : SU n) {δ : ℝ} (hu : radius U ≤ δ) (hd : δ < 2)
    (hw : (n : ℝ) * δ^2 < 16) :
    ∃ (H : Mat n) (h : H.IsHermitian),
      (∀ i, |h.eigenvalues i| ≤ cap δ) ∧ (∑ i, h.eigenvalues i) = 0 ∧
      (Complex.I • H)ᴴ = -(Complex.I • H) ∧ (Complex.I • H).trace = 0 ∧
      NormedSpace.exp (Complex.I • H) = U.val ∧
      0 < factor (cap δ) ∧
      factor (cap δ) * ‖Complex.I • H‖^2 / (2*n) ≤ defect U ∧
      defect U ≤ ‖Complex.I • H‖^2 / (2*n) := by
  obtain ⟨H,h,he,hs⟩ := principal U hu hd
  have hπ : cap δ ≤ π := arccos_le_pi _
  have hw' : (n : ℝ) * (∑ i, 2 * (1 - cos (h.eigenvalues i))) < 16 := by
    simp_rw [chord_exact, ← chart_identity h he]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ radius U from norm_nonneg _) hu 2) (by positivity)) hw
  have ht := det_exp_skew _ (skew_I h)
  rw [he, show U.val.det = 1 from U.property.2, angle_trace h] at ht
  have hz := no_winding h.eigenvalues (fun i => (hs i).trans hπ) hw' ht.symm
  exact ⟨H,h,hs,hz,skew_I h,by rw [angle_trace h, hz, Complex.ofReal_zero, zero_mul],
    he,factor_pos (arccos_nonneg _) hπ,sector_bounds h he hs hπ⟩

/-- Compact form for use on a gauge-fixed link or face. -/
def Controlled (U : SU n) (δ : ℝ) : Prop :=
  ∃ X : Mat n, Xᴴ = -X ∧ X.trace = 0 ∧ NormedSpace.exp X = U.val ∧
    0 < factor (cap δ) ∧ factor (cap δ) * ‖X‖^2 / (2*n) ≤ defect U ∧
      defect U ≤ ‖X‖^2 / (2*n)

theorem controlled (U : SU n) {δ : ℝ} (hu : radius U ≤ δ) (hd : δ < 2)
    (hw : (n : ℝ) * δ^2 < 16) : Controlled U δ := by
  obtain ⟨H,_,_,_,hx,ht,he,hb⟩ := small_chart U hu hd hw
  exact ⟨_,hx,ht,he,hb⟩

end YangMills.RG.Balaban

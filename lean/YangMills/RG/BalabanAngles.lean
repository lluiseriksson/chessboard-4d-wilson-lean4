import Mathlib

/-!
# Sharp sector bounds for the real trace defect

The exact scalar multiplier is sinc²(t/2). Concavity of sine gives
its endpoint minimum on a principal sector. Jordan's inequality gives
a convenient coarser estimate to exclude nonzero winding.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Real

def factor (t : ℝ) := sinc (t/2)^2

theorem half_angle (t : ℝ) : 1 - cos t = 2 * sin (|t|/2)^2 := by
  have h := sin_sq_eq_half_sub (|t|/2)
  rw [two_mul, add_halves, cos_abs] at h
  linarith

theorem chord_exact (t : ℝ) : 2 * (1 - cos t) = factor t * t^2 := by
  by_cases ht : t = 0
  · simp [ht]
  have h := sin_sq_eq_half_sub (t/2)
  rw [two_mul, add_halves] at h
  rw [factor, sinc_of_ne_zero (by positivity : t / 2 ≠ 0)]
  field_simp
  linarith

theorem factor_pos {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) : 0 < factor t := by
  rcases ht.eq_or_lt with h | h
  · simp [factor, ← h]
  rw [factor, sinc_of_ne_zero (by positivity : t / 2 ≠ 0)]
  exact pow_pos (div_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))
    (by positivity)) _

theorem chord_bounds {t a : ℝ} (ht : |t| ≤ a) (ha : a ≤ π) :
    factor a * t^2 ≤ 2 * (1 - cos t) ∧ 2 * (1 - cos t) ≤ t^2 := by
  refine ⟨?_, ?_⟩
  · have hn := (abs_nonneg t).trans ht
    rcases hn.eq_or_lt with h | h
    · have : t = 0 := abs_nonpos_iff.mp (ht.trans_eq h.symm)
      simp [this]
    have hs : sinc (a/2) * |t| ≤ 2 * sin (|t|/2) := by
      have hh := strictConcaveOn_sin_Icc.concaveOn.2
        (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
        (show a/2 ∈ Set.Icc 0 π from ⟨by positivity,by linarith⟩)
        (sub_nonneg.mpr (show |t| / a ≤ 1 from (div_le_one h).mpr ht))
        (show 0 ≤ |t| / a by positivity) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, sin_zero,
        show |t| / a * (a / 2) = |t| / 2 by field_simp] at hh
      rw [sinc_of_ne_zero (by positivity : a / 2 ≠ 0),
        show sin (a/2) / (a/2) * |t| = 2 * (|t| / a * sin (a/2)) by field_simp]
      linarith
    have hp : 0 ≤ sinc (a/2) := by
      rw [sinc_of_ne_zero (by positivity : a / 2 ≠ 0)]
      exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)) (by positivity)
    have hsq := pow_le_pow_left₀ (mul_nonneg hp (abs_nonneg _)) hs 2
    rw [mul_pow, sq_abs] at hsq
    rw [factor, half_angle]
    linarith
  · rw [chord_exact]
    exact mul_le_of_le_one_left (sq_nonneg t) (by
      unfold factor
      simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one (t/2)) 2)

theorem angle_le_chord {t : ℝ} (ht : |t| ≤ π) :
    t^2 ≤ (π/2)^2 * (2 * (1 - cos t)) := by
  have hs := mul_le_sin (show 0 ≤ |t|/2 by positivity) (by linarith)
  have he := mul_le_mul_of_nonneg_left hs pi_pos.le
  rw [show π * (2 / π * (|t| / 2)) = |t| by field_simp] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  rw [half_angle]
  linarith

theorem no_winding {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ π)
    (hs : (n : ℝ) * (∑ i, 2 * (1 - cos (a i))) < 16)
    (he : Complex.exp (↑(∑ i, a i) * Complex.I) = 1) : ∑ i, a i = 0 := by
  have h : (∑ i, a i)^2 < (2*π)^2 := by
    calc
      _ ≤ (n : ℝ) * ∑ i, a i ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=a))
      _ ≤ (n : ℝ) * ∑ i, (π/2)^2 * (2 * (1 - cos (a i))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => angle_le_chord (ha i))
          (by positivity)
      _ < _ := by
        rw [← Finset.mul_sum]
        linarith [mul_lt_mul_of_pos_left hs (pow_pos pi_pos 2)]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have heq : ∑ i, a i = k * (2*π) := by simpa using congrArg Complex.im hk
  rw [heq, mul_pow] at h
  have hk' : (k : ℝ)^2 < 1 := (mul_lt_mul_iff_left₀ (by positivity : 0 < (2*π)^2)).mp
    (by simpa using h)
  have : k = 0 := by
    have : k^2 < 1 := by exact_mod_cast hk'
    nlinarith [show k ≤ -1 ∨ k = 0 ∨ 1 ≤ k by omega]
  simp [heq, this]

end YangMills.RG.Balaban

import Mathlib

/-! Real inequalities used by the M4 unitary cube bounds, from ThreeCube.Bounds. -/
noncomputable section
namespace ThreeCube
theorem amgm3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x+y+z)^3 := by
  have e : 4 * ((x+y+z)^3 - 27*x*y*z) =
      (4*(x+y)+z)*(x+y-2*z)^2 + 27*z*(x-y)^2 := by ring
  have h : 0 ≤ (4*(x+y)+z)*(x+y-2*z)^2 + 27*z*(x-y)^2 := by positivity
  linarith only [e,h]

/-- The nonnegative-root form of the envelope. -/
def curve (s : ℝ) : ℝ := 2*s + 2*(√(s/3))^3

theorem curve_formula (s : ℝ) (hs : 0 ≤ s) :
    curve s = 2*s + 2/(3*√3) * s * √s := by
  have e : (√(s/3))^3 = s/3 * (√s / √3) := by
    rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_div hs]
  rw [curve, e]
  ring

end ThreeCube

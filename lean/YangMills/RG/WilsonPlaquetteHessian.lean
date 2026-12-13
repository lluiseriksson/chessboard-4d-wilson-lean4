import YangMills.RG.ConcreteGaugeRGFidelity

/-!
# Local SU(N) Wilson action in Frobenius distance

For the identity-centred energy N - Re tr U we compute the second derivative
along U exp(tX) in a traceless skew-Hermitian direction. The curve stays in
SU(N). The Hessian loses exactly half the squared Frobenius norm of (U-I)X.
This calculation is for one plaquette, before pulling back to link variables.
-/

noncomputable section
namespace YangMills.RG.Plaquette
open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev SU (n : ℕ) := SUN_State_Concrete n

variable {n : ℕ}

/-- Diagonalize iX and evaluate the determinant and trace in that basis. -/
theorem det_exp_skew (X : Mat n) (hX : Xᴴ = -X) :
    (exp X).det = Complex.exp X.trace := by
  have hh : (Complex.I • X).IsHermitian := by
    change (Complex.I • X)ᴴ = _
    rw [conjTranspose_smul, hX, Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  let V : (Mat n)ˣ := Unitary.toUnits hh.eigenvectorUnitary
  let d : Fin n → ℂ := -Complex.I • (RCLike.ofReal ∘ hh.eigenvalues)
  have he : X = V.val * diagonal d * (V⁻¹).val := by
    have e := congrArg (fun A : Mat n => -Complex.I • A) hh.spectral_theorem
    dsimp only at e
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at e
    exact e
  rw [he, Matrix.exp_units_conj, Matrix.det_units_conj, Matrix.trace_units_conj,
    Matrix.exp_diagonal, det_diagonal, trace_diagonal, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ =>
    (map_exp (Pi.evalRingHom (fun _ : Fin n => ℂ) i) (continuous_apply i) d).trans
      (congrFun Complex.exp_eq_exp_ℂ (d i)).symm

theorem exp_mem_SU (X : Mat n) (hX : Xᴴ = -X) (ht : X.trace = 0) (t : ℝ) :
    exp (t • X) ∈ specialUnitaryGroup (Fin n) ℂ := by
  have hs : (t • X)ᴴ = -(t • X) := by rw [conjTranspose_smul, star_trivial, hX]; exact smul_neg t X
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hs,
      ← Matrix.exp_add_of_commute (t • X) (-(t • X)) (by show _ * _ = _ * _; rw [Matrix.mul_neg, Matrix.neg_mul]), add_neg_cancel, exp_zero]
  · rw [det_exp_skew _ hs, show (t • X).trace = t • X.trace from trace_smul t X, ht, show t • (0 : ℂ) = 0 from smul_zero t, Complex.exp_zero]

theorem frobenius_sq (A : Mat n) : ‖A‖^2 = (Aᴴ * A).trace.re := by
  rw [Matrix.frobenius_norm_def]
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity : 0 ≤
    ∑ i, ∑ j, ‖A i j‖^2)]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

variable [NeZero n]

def cost (U : SU n) := (n : ℝ) - fundamentalObservable n U

theorem cost_eq (U : SU n) : cost U = ‖U.val - 1‖^2 / 2 := by
  have hu : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.property.1
  rw [frobenius_sq, conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, hu,
    Matrix.mul_one, Matrix.one_mul, trace_sub, trace_sub, trace_sub, trace_conjTranspose, trace_one]
  simp [cost, fundamentalObservable]
  ring

theorem cost_nonneg (U : SU n) : 0 ≤ cost U := by rw [cost_eq]; positivity

theorem cost_cont : Continuous (cost (n := n)) :=
  continuous_const.sub (Complex.continuous_re.comp (continuous_trace_sub n))

local instance : NormedSpace ℝ (Mat n) := Matrix.frobeniusNormedSpace

def realTrace (n : ℕ) : Mat n →L[ℝ] ℝ :=
  Complex.reCLM.comp ⟨Matrix.traceLinearMap (Fin n) ℝ ℂ, continuous_id.matrix_trace⟩

def along (U : SU n) (X : Mat n) (t : ℝ) : ℝ :=
  n - realTrace n (U.val * exp (t • X))

theorem along_eq (U : SU n) (X : Mat n) (hX : Xᴴ = -X) (ht : X.trace = 0) (t : ℝ) :
    along U X t = cost (U * ⟨_, exp_mem_SU X hX ht t⟩) := rfl

theorem clm_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] ℝ) {f : ℝ → E} {v : E} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun a => T (f a)) (T v) t :=
  T.hasFDerivAt.comp_hasDerivAt t h

omit [NeZero n] in
theorem realTrace_deriv {f : ℝ → Mat n} {v : Mat n} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun a => realTrace n (f a)) (realTrace n v) t := by
  exact @clm_deriv (Mat n) Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace (realTrace n) f v t h

omit [NeZero n]

theorem along_deriv (U : SU n) (X : Mat n) (t : ℝ) :
    deriv (along U X) t = -realTrace n (U.val * (exp (t • X) * X)) := by
  have h := realTrace_deriv
    ((hasDerivAt_exp_smul_const X t).const_mul U.val)
  exact (h.const_sub (n : ℝ)).deriv

theorem second_deriv (U : SU n) (X : Mat n) (hX : Xᴴ = -X) :
    deriv (deriv (along U X)) 0 = (Xᴴ * U.val * X).trace.re := by
  rw [show deriv (along U X) = _ from funext (along_deriv U X)]
  have h := realTrace_deriv
    (((hasDerivAt_exp_smul_const X (0 : ℝ)).mul_const X).const_mul U.val)
  refine h.neg.deriv.trans ?_
  rw [show (0 : ℝ) • X = 0 from zero_smul _ X, exp_zero, Matrix.one_mul,
    trace_mul_cycle, hX, Matrix.mul_neg, Matrix.neg_mul, trace_neg, Complex.neg_re, trace_mul_comm]
  rfl

theorem second_deriv_exact (U : SU n) (X : Mat n) (hX : Xᴴ = -X) :
    deriv (deriv (along U X)) 0 = ‖X‖^2 - ‖(U.val - 1) * X‖^2 / 2 := by
  have hu : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.property.1
  have he : (Xᴴ * U.valᴴ * X).trace.re = (Xᴴ * U.val * X).trace.re := by
    have h := congrArg Complex.re (trace_conjTranspose (Xᴴ * U.val * X))
    simpa [Matrix.mul_assoc] using h
  rw [second_deriv U X hX, frobenius_sq, frobenius_sq, conjTranspose_mul,
    Matrix.mul_assoc Xᴴ (U.val - 1)ᴴ, ← Matrix.mul_assoc (U.val - 1)ᴴ, conjTranspose_sub, conjTranspose_one,
    sub_mul, mul_sub, hu, Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, trace_sub, Complex.sub_re,
    ← Matrix.mul_assoc, he]
  ring

/-- Two-sided Hessian control throughout the Frobenius ball. -/
theorem small_field_hessian (U : SU n) (X : Mat n) (hX : Xᴴ = -X)
    {δ : ℝ} (hU : ‖U.val - 1‖ ≤ δ) :
    (1 - δ^2 / 2) * ‖X‖^2 ≤ deriv (deriv (along U X)) 0 ∧
      deriv (deriv (along U X)) 0 ≤ ‖X‖^2 := by
  rw [second_deriv_exact U X hX]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((frobenius_norm_mul (U.val-1) X).trans
    (mul_le_mul_of_nonneg_right hU (norm_nonneg X))) 2
  rw [mul_pow] at h
  constructor <;> linarith [sq_nonneg ‖(U.val-1) * X‖]

end YangMills.RG.Plaquette

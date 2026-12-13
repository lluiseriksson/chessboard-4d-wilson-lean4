import YangMills.RG.WilsonPlaquetteSplit

/-!
# Principal exponential coordinates for a plaquette

Use the C*-algebra argument for the inverse of the exponential. The
operator norm only selects the branch. All quadratic forms use the
Frobenius norm. The trace obstruction is treated in BalabanChart.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette Matrix NormedSpace Real
variable {n : ℕ}

section
open scoped Matrix.Norms.Frobenius

theorem col_estimate (A : Mat n) (x : EuclideanSpace ℂ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := frobenius_norm_mul A (replicateCol Unit x.ofLp)
  rw [show A * replicateCol Unit x.ofLp = replicateCol Unit (A *ᵥ x.ofLp) from rfl,
    frobenius_norm_replicateCol, frobenius_norm_replicateCol, WithLp.toLp_ofLp] at h
  exact h

def frob (A : Mat n) := ‖A‖

theorem frob_nonneg (A : Mat n) : 0 ≤ frob A := norm_nonneg A

theorem skew_I {H : Mat n} (h : H.IsHermitian) :
    (Complex.I • H)ᴴ = -(Complex.I • H) := by
  rw [conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_I, neg_smul]

theorem angle_norm {H : Mat n} (h : H.IsHermitian) :
    ‖Complex.I • H‖^2 = ∑ i, (h.eigenvalues i)^2 := by
  let V : (Mat n)ˣ := Unitary.toUnits h.eigenvectorUnitary
  let a : Fin n → ℂ := fun i => h.eigenvalues i
  have he : H = V.val * diagonal a * (V⁻¹).val := h.spectral_theorem
  have hs : H * H = V.val * diagonal (fun i => a i * a i) * (V⁻¹).val := by
    conv_lhs => rw [he]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (V⁻¹).val,
      ← Matrix.mul_assoc (V⁻¹).val, show (V⁻¹).val * V.val = 1 from V.inv_val, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal a),
      diagonal_mul_diagonal, Matrix.mul_assoc]
  rw [norm_smul, Complex.norm_I, one_mul, frobenius_sq, h.eq, hs, trace_units_conj,
    trace_diagonal, Complex.re_sum]
  simp [a, sq]

theorem angle_trace {H : Mat n} (h : H.IsHermitian) :
    (Complex.I • H).trace = (↑(∑ i, h.eigenvalues i) : ℂ) * Complex.I := by
  rw [trace_smul, h.trace_eq_sum_eigenvalues, Complex.ofReal_sum, smul_eq_mul, mul_comm]
  rfl

theorem angle_energy {H : Mat n} (h : H.IsHermitian) :
    (n : ℝ) - (NormedSpace.exp (Complex.I • H)).trace.re =
      ∑ i, (1 - cos (h.eigenvalues i)) := by
  let V : (Mat n)ˣ := Unitary.toUnits h.eigenvectorUnitary
  let a : Fin n → ℂ := fun i => (h.eigenvalues i : ℂ) * Complex.I
  have he : Complex.I • H = V.val * diagonal a * (V⁻¹).val := by
    have e := congrArg (fun A : Mat n => Complex.I • A) h.spectral_theorem
    dsimp only at e
    rw [Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at e
    have ea : Complex.I • (RCLike.ofReal ∘ h.eigenvalues : Fin n → ℂ) = a := by
      funext i
      exact mul_comm _ _
    rw [ea] at e
    exact e
  have e (i : Fin n) : NormedSpace.exp a i = Complex.exp (a i) :=
    (map_exp (Pi.evalRingHom (fun _ : Fin n => ℂ) i) (continuous_apply i) a).trans
      (congrFun Complex.exp_eq_exp_ℂ (a i)).symm
  rw [he, Matrix.exp_units_conj, Matrix.trace_units_conj, Matrix.exp_diagonal,
    trace_diagonal, Complex.re_sum, Finset.sum_sub_distrib]
  simp [e, a, Complex.exp_ofReal_mul_I_re]

end

/-- Maximum absolute principal angle for a chord of length δ. -/
def cap (δ : ℝ) := arccos (1 - δ^2 / 2)

section
open scoped Matrix.Norms.L2Operator

theorem op_le_frob (A : Mat n) : ‖A‖ ≤ frob A := by
  rw [cstar_norm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (frob_nonneg A) (col_estimate A)

local instance : CStarAlgebra (Mat n) where

variable [NeZero n]

theorem eigen_le {H : Mat n} (h : H.IsHermitian) (i : Fin n) :
    |h.eigenvalues i| ≤ ‖H‖ := by
  rw [← Real.norm_eq_abs]
  exact spectrum.norm_le_norm_of_mem (h.eigenvalues_mem_spectrum_real i)

theorem principal (U : SU n) {δ : ℝ} (hu : radius U ≤ δ) (hd : δ < 2) :
    ∃ (H : Mat n) (h : H.IsHermitian), NormedSpace.exp (Complex.I • H) = U.val ∧
      ∀ i, |h.eigenvalues i| ≤ cap δ := by
  let u : unitary (Mat n) := ⟨U.val, U.property.1⟩
  have hle : ‖u.val - 1‖ ≤ δ := (op_le_frob _).trans hu
  have hlt : ‖u.val - 1‖ < 2 := hle.trans_lt hd
  let H := Unitary.argSelfAdjoint u
  have h : (H.val : Mat n).IsHermitian := H.property
  have hex : selfAdjoint.expUnitary H = u := expUnitary_argSelfAdjoint hlt
  have heq : NormedSpace.exp (Complex.I • H.val) = U.val := congrArg Subtype.val hex
  refine ⟨H.val, h, heq, fun i => ?_⟩
  have he : |h.eigenvalues i| ≤ ‖H‖ := eigen_le h i
  refine he.trans ?_
  rw [show ‖H‖ = _ from Unitary.norm_argSelfAdjoint (u := u) hlt]
  exact arccos_le_arccos (sub_le_sub_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by norm_num)) _)

end
end YangMills.RG.Balaban

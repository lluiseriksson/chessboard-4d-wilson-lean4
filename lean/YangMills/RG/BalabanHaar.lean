import YangMills.RG.WilsonPeierls

/-!
# An elementary, explicit entropy bound for the Haar ball

Quantize real and imaginary parts in the ambient matrix cube. Each
nonempty cell lies in a left translate of the open Frobenius ball.
Subadditivity only needs an outer measure bound on each cell.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
variable {n k : ℕ}

def bin (k : ℕ) (x : ℝ) (hx : |x| ≤ 1) : Fin (2*k+1) :=
  ⟨⌊k * (x+1)⌋₊, by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ x+1))).mpr
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]⟩

theorem bin_close {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
    (hk : 0 < (k : ℝ)) (h : bin k x hx = bin k y hy) : |x-y| ≤ 1/(k : ℝ) := by
  have he : ⌊(k:ℝ)*(x+1)⌋₊ = ⌊(k:ℝ)*(y+1)⌋₊ := congrArg Fin.val h
  have hx1 := Nat.floor_le (mul_nonneg hk.le (by linarith [(abs_le.mp hx).1] : 0 ≤ x+1))
  have hy1 := Nat.floor_le (mul_nonneg hk.le (by linarith [(abs_le.mp hy).1] : 0 ≤ y+1))
  have hx2 := Nat.lt_floor_add_one ((k:ℝ)*(x+1))
  have hy2 := Nat.lt_floor_add_one ((k:ℝ)*(y+1))
  rw [he] at hx1 hx2
  rw [le_div_iff₀ hk, ← abs_of_pos hk, ← abs_mul, abs_le]
  constructor <;> linarith

abbrev Grid (n k : ℕ) := Fin n × Fin n → Fin (2*k+1) × Fin (2*k+1)

def code (k : ℕ) (U : SU n) : Grid n k := fun (i,j) =>
  ⟨bin k (U.val i j).re ((Complex.abs_re_le_norm _).trans
    (entry_norm_bound_of_unitary U.property.1 i j)),
   bin k (U.val i j).im ((Complex.abs_im_le_norm _).trans
    (entry_norm_bound_of_unitary U.property.1 i j))⟩

theorem entry_close {U V : SU n} (hk : 0 < (k : ℝ)) (h : code k U = code k V)
    (i j : Fin n) : ‖(U.val - V.val) i j‖^2 ≤ (2/(k : ℝ))^2 := by
  have hr := bin_close
    (hx := (Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary U.property.1 i j))
    (hy := (Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary V.property.1 i j))
    hk (congrArg Prod.fst (congrFun h (i,j)))
  have hi := bin_close
    (hx := (Complex.abs_im_le_norm _).trans (entry_norm_bound_of_unitary U.property.1 i j))
    (hy := (Complex.abs_im_le_norm _).trans (entry_norm_bound_of_unitary V.property.1 i j))
    hk (congrArg Prod.snd (congrFun h (i,j)))
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h1 h2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Matrix.sub_apply,
    Complex.sub_re, Complex.sub_im, show 2/(k : ℝ) = 2*(1/k) by ring]
  nlinarith [sq_nonneg (1/(k : ℝ))]

theorem relative_radius (U V : SU n) : radius (V⁻¹ * U) = ‖U.val - V.val‖ := by
  have h : V.val * V.valᴴ = 1 := mem_unitaryGroup_iff.mp V.property.1
  have he : V.valᴴ * V.val = 1 := mem_unitaryGroup_iff'.mp V.property.1
  change ‖V.valᴴ * U.val - 1‖ = _
  rw [show V.valᴴ * U.val - 1 = V.valᴴ * (U.val - V.val) by rw [Matrix.mul_sub, he]]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_sq, frobenius_sq, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc V.val, h, Matrix.one_mul]

theorem cell_bound {U V : SU n} (hk : 0 < (k : ℝ)) (h : code k U = code k V) :
    radius (V⁻¹ * U) ≤ 2*n/(k : ℝ) := by
  rw [relative_radius]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [frobenius_norm_def]
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity : 0 ≤
    ∑ i, ∑ j, ‖(U.val - V.val) i j‖^2)]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2/(k : ℝ))^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry_close hk h i j
    _ = _ := by simp [nsmul_eq_mul]; ring

def mesh (n : ℕ) (ρ : ℝ) : ℕ := ⌊2*n/ρ⌋₊ + 1

def entropy (n : ℕ) (ρ : ℝ) := 2 * (n:ℝ)^2 * Real.log (2 * (mesh n ρ : ℝ) + 1)

variable [NeZero n]

theorem cell_mass {ρ : ℝ} (hr : 0 < ρ) (c : Grid n (mesh n ρ)) :
    (sunHaarProb n).real {U : SU n | code (mesh n ρ) U = c} ≤ ballMass n ρ := by
  letI := instIsMulLeftInvariantSunHaarProb n
  let k := mesh n ρ
  have hk : 0 < (k:ℝ) := by unfold k mesh; positivity
  have hk' : 2*(n:ℝ)/k < ρ := by
    rw [div_lt_iff₀ hk, mul_comm ρ, ← div_lt_iff₀ hr]
    simpa [k, mesh] using Nat.lt_floor_add_one (2*n/ρ)
  by_cases hc : ∃ V : SU n, code k V = c
  · obtain ⟨V,hV⟩ := hc
    have hs : {U : SU n | code k U = c} ⊆ (fun U => V⁻¹ * U) ⁻¹' ball n ρ :=
      fun U hU => lt_of_le_of_lt (cell_bound hk (Eq.trans hU hV.symm)) hk'
    refine (measureReal_mono (μ:=sunHaarProb n) hs).trans_eq ?_
    rw [Measure.real, measure_preimage_mul]
    rfl
  · have he : {U : SU n | code k U = c} = ∅ := Set.eq_empty_of_forall_notMem
      (fun U h => hc ⟨U,h⟩)
    change (sunHaarProb n).real {U : SU n | code k U = c} ≤ _
    rw [he, measureReal_empty]
    exact (ballMass_pos n hr).le

theorem haar_entropy (n : ℕ) [NeZero n] {ρ : ℝ} (hr : 0 < ρ) :
    -Real.log (ballMass n ρ) ≤ entropy n ρ := by
  let k := mesh n ρ
  let C := fun c : Grid n k => {U : SU n | code k U = c}
  have hu : Set.univ = ⋃ c, C c := by ext U; simp [C]
  have h : 1 ≤ (Fintype.card (Grid n k) : ℝ) * ballMass n ρ := by
    calc
      _ = (sunHaarProb n).real (⋃ c, C c) := by rw [← hu, probReal_univ]
      _ ≤ ∑ c, (sunHaarProb n).real (C c) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _c : Grid n k, ballMass n ρ := Finset.sum_le_sum fun _ _ => cell_mass hr _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  simp only [Grid, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] at h
  push_cast at h
  have hh := Real.log_le_log (by norm_num) h
  rw [Real.log_one, Real.log_mul (by positivity) (ballMass_pos n hr).ne',
    Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hh
  push_cast at hh
  unfold entropy
  dsimp [k] at hh
  linarith

end YangMills.RG.Balaban

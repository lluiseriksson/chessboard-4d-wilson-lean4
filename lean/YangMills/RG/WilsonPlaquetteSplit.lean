import YangMills.RG.WilsonPlaquetteHessian

/-!
# Small and large plaquettes and the cost of a specified defect set

The Frobenius ball is about I. The identity-centred sign of the action
is converted to the repository convention in WilsonPeierls.
-/

noncomputable section
namespace YangMills.RG.Plaquette
open Matrix MeasureTheory GaugeConfig
open scoped Matrix.Norms.Frobenius
variable {n d L : ℕ} [NeZero n] [NeZero d] [NeZero L]

def radius (U : SU n) := ‖U.val - 1‖
def ball (n : ℕ) (δ : ℝ) : Set (SU n) := {U | radius U < δ}
def ballMass (n : ℕ) [NeZero n] (δ : ℝ) := (sunHaarProb n).real (ball n δ)

omit [NeZero n] in
theorem radius_cont : Continuous (radius (n := n)) :=
  (continuous_subtype_val.sub continuous_const).norm

theorem ballMass_pos (n : ℕ) [NeZero n] {δ : ℝ} (hd : 0 < δ) : 0 < ballMass n δ := by
  have ho : IsOpen (ball n δ) := isOpen_lt radius_cont continuous_const
  have hm : (1 : SU n) ∈ ball n δ := by
    change ‖(1 : Mat n) - 1‖ < δ
    rwa [sub_self, norm_zero]
  exact ENNReal.toReal_pos (ho.measure_pos (sunHaarProb n) ⟨_, hm⟩).ne' (measure_ne_top _ _)

/-- A split with a genuine second derivative on SU(n), and with the
large-field factor normalized to 1 at the identity. -/
theorem field_split (U : SU n) {β δ : ℝ} (hb : 0 ≤ β) (hd : 0 < δ) (hd' : δ ≤ 1) :
    (U ∈ ball n δ ∧ cost U = radius U ^ 2 / 2 ∧
      ∀ X : Mat n, Xᴴ = -X → X.trace = 0 →
        (∀ t : ℝ, NormedSpace.exp (t • X) ∈ specialUnitaryGroup (Fin n) ℂ) ∧
        ‖X‖^2 / 2 ≤ deriv (deriv (along U X)) 0 ∧ deriv (deriv (along U X)) 0 ≤ ‖X‖^2) ∨
    (U ∉ ball n δ ∧ Real.exp (-β * cost U) ≤ Real.exp (-β * δ^2 / 2)) := by
  by_cases hu : radius U < δ
  · refine Or.inl ⟨hu, cost_eq U, fun X hx ht => ⟨exp_mem_SU X hx ht, ?_⟩⟩
    obtain ⟨hl,hh⟩ := small_field_hessian U X hx (hu.le.trans hd')
    exact ⟨by linarith,hh⟩
  · refine Or.inr ⟨hu, Real.exp_le_exp.mpr ?_⟩
    rw [cost_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hd.le (le_of_not_gt hu) _) (neg_nonpos.mpr hb))
      (by norm_num)

omit [NeZero n] in
theorem radius_mul (U V : SU n) : radius (U*V) ≤ radius U + radius V := by
  have hu : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.property.1
  have he (A : Mat n) : ‖U.val * A‖ = ‖A‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [frobenius_sq, frobenius_sq, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.valᴴ, hu, Matrix.one_mul]
  change ‖U.val * V.val - 1‖ ≤ ‖U.val - 1‖ + ‖V.val - 1‖
  rw [show U.val * V.val - 1 = (U.val - 1) + U.val * (V.val - 1) by
        rw [Matrix.mul_sub, Matrix.mul_one]; abel]
  exact (norm_add_le _ _).trans (by rw [he])

omit [NeZero n] in
theorem radius_inv (U : SU n) : radius U⁻¹ = radius U := by
  change ‖U.valᴴ - 1‖ = ‖U.val - 1‖
  rw [← frobenius_norm_conjTranspose (U.val - 1), conjTranspose_sub, conjTranspose_one]

abbrev Config (d L n : ℕ) [NeZero d] [NeZero L] := GaugeConfig d L (SU n)
abbrev Links (d L n : ℕ) := PosEdge d L → SU n
abbrev productLaw (d L n : ℕ) [NeZero n] := Measure.pi fun _ : PosEdge d L => sunHaarProb n

def action (A : Config d L n) := ∑ p : ConcretePlaquette d L, cost (plaquetteHolonomy A p)
def bad (n : ℕ) (δ : ℝ) (S : Finset (ConcretePlaquette d L)) : Set (Config d L n) :=
  {A | ∀ p ∈ S, δ ≤ radius (plaquetteHolonomy A p)}
def smallLinks (d L n : ℕ) (ρ : ℝ) : Set (Links d L n) :=
  Set.pi Set.univ (fun _ => ball n ρ)

theorem measurable_bad (δ : ℝ) (S : Finset (ConcretePlaquette d L)) :
    MeasurableSet (bad n δ S) := by
  have h : bad n δ S = ⋂ p ∈ S, {A : Config d L n | δ ≤ radius (plaquetteHolonomy A p)} := by
    ext; simp [bad]
  rw [h]
  exact MeasurableSet.biInter S.countable_toSet fun p _ =>
    measurableSet_le measurable_const (radius_cont.measurable.comp (measurable_plaquetteHolonomy p))

omit [NeZero n] in
theorem links_hol (x : Links d L n) (p : ConcretePlaquette d L) :
    plaquetteHolonomy (gaugeConfigEquiv x) p =
      x ⟨⟨p.site,p.dir1,true⟩,rfl⟩ * x ⟨⟨p.site.shift p.dir1,p.dir2,true⟩,rfl⟩ *
      (x ⟨⟨p.site.shift p.dir2,p.dir1,true⟩,rfl⟩)⁻¹ * (x ⟨⟨p.site,p.dir2,true⟩,rfl⟩)⁻¹ := rfl

theorem action_cont :
    Continuous (fun x : Links d L n => action (gaugeConfigEquiv x)) := by
  refine continuous_finset_sum _ fun p _ => cost_cont.comp ?_
  simp only [links_hol]
  fun_prop

theorem large_cost {δ : ℝ} (hd : 0 ≤ δ) {S : Finset (ConcretePlaquette d L)}
    {A : Config d L n} (ha : A ∈ bad n δ S) :
    (S.card : ℝ) * δ^2 / 2 ≤ action A := by
  calc
    _ = ∑ _p ∈ S, δ^2 / 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ ∑ p ∈ S, cost (plaquetteHolonomy A p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [cost_eq]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hd (ha p hp) 2) (by norm_num)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => cost_nonneg _)

theorem large_weight {β δ : ℝ} (hb : 0 ≤ β) (hd : 0 ≤ δ) {S : Finset (ConcretePlaquette d L)}
    {A : Config d L n} (ha : A ∈ bad n δ S) :
    Real.exp (-β * action A) ≤ Real.exp (-β * δ^2 / 2) ^ S.card := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  exact (mul_le_mul_of_nonpos_left (large_cost hd ha) (neg_nonpos.mpr hb)).trans (le_of_eq (by ring))

theorem small_cost {ρ : ℝ} {x : Links d L n} (hx : x ∈ smallLinks d L n ρ) :
    action (gaugeConfigEquiv x) ≤ (Fintype.card (ConcretePlaquette d L) : ℝ) * (8*ρ^2) := by
  have hr (e : PosEdge d L) : radius (x e) < ρ := hx e (Set.mem_univ _)
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p _ => ?_
  have h : radius (plaquetteHolonomy (gaugeConfigEquiv x) p) ≤ 4*ρ := by
    rw [links_hol, show 4*ρ = ρ+ρ+ρ+ρ by ring]
    refine (radius_mul _ _).trans (add_le_add ((radius_mul _ _).trans
      (add_le_add ((radius_mul _ _).trans (add_le_add (hr _).le (hr _).le)) ?_)) ?_)
    all_goals rw [radius_inv]; exact (hr _).le
  rw [cost_eq]
  have hi := pow_le_pow_left₀ (show 0 ≤ radius (plaquetteHolonomy (gaugeConfigEquiv x) p) from
    norm_nonneg _) h 2
  unfold radius at hi
  linarith

theorem small_mass (d L n : ℕ) [NeZero n] (ρ : ℝ) :
    (productLaw d L n).real (smallLinks d L n ρ) = ballMass n ρ ^ Fintype.card (PosEdge d L) := by
  unfold Measure.real smallLinks productLaw ballMass
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
  rfl

end YangMills.RG.Plaquette

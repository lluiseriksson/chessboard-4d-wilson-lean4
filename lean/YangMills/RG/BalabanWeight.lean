import YangMills.RG.BalabanRG

/-!
# Wilson density in the normalized chart

This compares the weight on the original link space. The logarithms
are plaquette coordinates with dependencies, not independent Gaussian
variables. No change of integration measure to a product of Lie algebras
is made.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette GaugeConfig Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
variable {L n : ℕ} [NeZero L] [NeZero n] {β δ : ℝ}

def density (β : ℝ) (A : Config 4 L n) :=
  Real.exp (-β * ∑ p : ConcretePlaquette 4 L, defect (plaquetteHolonomy A p))

theorem density_eq (β : ℝ) (A : Config 4 L n) :
    density β A = Real.exp (-(β/n) * action A) := by
  have he (U : SU n) : defect U = cost U / n := by
    rw [defect_eq, cost_eq, div_div]
    rfl
  unfold density action
  simp_rw [he, ← Finset.sum_div]
  congr 1
  ring

/-- This density, including its partition function, gives exactly
the repository's Wilson law at bare parameter -(β/n). -/
theorem gibbs_integral (β : ℝ) (F : Config 4 L n → ℝ) :
    ∫ A, F A ∂gibbs L n β =
      (∫ x, F (gaugeConfigEquiv x) * density β (gaugeConfigEquiv x) ∂productLaw 4 L n) /
        (∫ x, density β (gaugeConfigEquiv x) ∂productLaw 4 L n) := by
  rw [law_integral, neg_neg]
  simp_rw [density_eq]
  rfl

/-- Joint quadratic sandwich for every configuration in the closed region. -/
theorem small_weight {A : Config 4 L n} (ha : A ∈ region L n δ) (hd : δ < 2)
    (hw : (n : ℝ) * δ^2 < 16) (hb : 0 ≤ β) :
    ∃ X : ConcretePlaquette 4 L → Mat n,
      (∀ p, (X p)ᴴ = -(X p) ∧ (X p).trace = 0 ∧
        NormedSpace.exp (X p) = (plaquetteHolonomy A p).val) ∧
      Real.exp (-β * (∑ p, ‖X p‖^2) / (2*n)) ≤ density β A ∧
      density β A ≤ Real.exp (-β * factor (cap δ) * (∑ p, ‖X p‖^2) / (2*n)) := by
  have hc (p : ConcretePlaquette 4 L) := controlled _ (ha p) hd hw
  unfold Controlled at hc
  choose X hx using hc
  have hl := Finset.sum_le_sum (s:=Finset.univ) fun p _ => (hx p).2.2.2.2.1
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun p _ => (hx p).2.2.2.2.2
  rw [← Finset.sum_div, ← Finset.mul_sum] at hl
  rw [← Finset.sum_div] at hu
  refine ⟨X,fun p => ⟨(hx p).1,(hx p).2.1,(hx p).2.2.1⟩,?_,?_⟩
  · rw [density, Real.exp_le_exp, mul_div_assoc]
    exact mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr hb)
  · rw [density, Real.exp_le_exp, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hb)

/-- The unnormalized penalty before any entropy loss. -/
theorem large_weight_blocks {A : Config 4 (2*L) n} {B : Finset (FinBox 4 L)}
    (ha : A ∈ contains n δ B) (hd : 0 ≤ δ) (hb : 0 ≤ β) :
    density β A ≤ Real.exp (-β * δ^2 * B.card / (2*n)) := by
  have hh := many_cost hd (count_faces (A:=A) (δ:=δ) (Finset.card_le_card (show B ⊆ blocks A δ from ha)))
  rw [density_eq, Real.exp_le_exp]
  exact (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr
    (by positivity : 0 ≤ β/n))).trans_eq (by ring)

end YangMills.RG.Balaban

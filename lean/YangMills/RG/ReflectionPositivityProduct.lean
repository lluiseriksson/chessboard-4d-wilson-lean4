import Mathlib

/-!
# Reflection positivity of a product measure across a plane of coordinates

Coordinates `ι` carry a reflection `r`; a set `P` of coordinates lies strictly on
the plus side, its image under `r` strictly on the minus side, and the remaining
coordinates are fixed by the reflection.  The reflection acts on a configuration
`X : ι → G` by `(θ X) e = j e (X (r e))` with measure-preserving maps `j e`.

For a bounded measurable `F` depending only on the coordinates that are not
strictly on the minus side, `0 ≤ ∫ F X * F (θ X)`: conditionally on the fixed
coordinates the two sides are independent and mirror images of each other.
The Cauchy–Schwarz inequality for the reflection form follows.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace YangMills.RG.ReflPos
open MeasureTheory
open scoped Classical

variable {ι G : Type*} [Fintype ι] [MeasurableSpace G]

/-- Reflection data on a product space. -/
structure Reflection (ι G : Type*) [MeasurableSpace G] (μ : Measure G) where
  r : ι → ι
  j : ι → G → G
  P : ι → Prop
  r_invol : ∀ e, r (r e) = e
  j_meas : ∀ e, MeasurePreserving (j e) μ μ
  j_invol : ∀ e g, j e (j (r e) g) = g
  disj : ∀ e, P e → ¬ P (r e)
  fix : ∀ e, ¬ P e → ¬ P (r e) → r e = e ∧ ∀ g, j e g = g

variable {μ : Measure G} (ρ : Reflection ι G μ)

namespace Reflection

/-- The reflection of configurations. -/
def θ (X : ι → G) : ι → G := fun e => ρ.j e (X (ρ.r e))

/-- A function sees only the closed plus side. -/
def Plus {α : Type*} (F : (ι → G) → α) : Prop :=
  ∀ X Y : ι → G, (∀ e, ¬ ρ.P (ρ.r e) → X e = Y e) → F X = F Y

/-- Glue a fixed part `C`, a plus part `A` and a mirrored plus part `B`. -/
def glue (p : (ι → G) × ((ι → G) × (ι → G))) : ι → G := fun e =>
  if ρ.P e then p.2.1 e else if ρ.P (ρ.r e) then ρ.j e (p.2.2 (ρ.r e)) else p.1 e

theorem θ_θ (X : ι → G) : ρ.θ (ρ.θ X) = X := by
  funext e
  simp only [θ, ρ.r_invol, ρ.j_invol]

theorem measurable_θ : Measurable ρ.θ :=
  measurable_pi_iff.mpr fun e => (ρ.j_meas e).measurable.comp (measurable_pi_apply _)

theorem measurable_glue : Measurable ρ.glue := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h1 : ρ.P e
  · simp only [glue, h1, if_true]
    exact (measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)
  · by_cases h2 : ρ.P (ρ.r e)
    · simp only [glue, h1, h2, if_true, if_false]
      exact (ρ.j_meas e).measurable.comp
        ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
    · simp only [glue, h1, h2, if_false]
      exact (measurable_pi_apply e).comp measurable_fst

theorem θ_glue (C A B : ι → G) : ρ.θ (ρ.glue (C, A, B)) = ρ.glue (C, B, A) := by
  funext e
  simp only [θ, glue, ρ.r_invol]
  by_cases h1 : ρ.P e
  · have h2 := ρ.disj e h1
    simp only [h1, h2, if_true, if_false, ρ.j_invol]
  · by_cases h2 : ρ.P (ρ.r e)
    · simp only [h1, h2, if_true, if_false]
    · obtain ⟨hr, hj⟩ := ρ.fix e h1 h2
      simp only [h1, if_false, hj, hr]

theorem Plus.glue_eq {α : Type*} {F : (ι → G) → α} (hF : ρ.Plus F) (C A B : ι → G) :
    F (ρ.glue (C, A, B)) = F (ρ.glue (C, A, A)) := by
  refine hF _ _ fun e he => ?_
  simp only [glue, he, if_false]

variable [IsProbabilityMeasure μ]

theorem map_glue :
    ((Measure.pi fun _ : ι => μ).prod
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ))).map ρ.glue =
      Measure.pi fun _ : ι => μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply ρ.measurable_glue (MeasurableSet.univ_pi hs)]
  let sA : ι → Set G := fun e => if ρ.P e then s e else Set.univ
  let sB : ι → Set G := fun e => if ρ.P e then ρ.j (ρ.r e) ⁻¹' s (ρ.r e) else Set.univ
  let sC : ι → Set G := fun e => if ρ.P e ∨ ρ.P (ρ.r e) then Set.univ else s e
  have hpre : ρ.glue ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ sC) ×ˢ ((Set.pi Set.univ sA) ×ˢ (Set.pi Set.univ sB)) := by
    ext ⟨C, A, B⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · by_cases h1 : ρ.P e
        · simp only [sC, h1, true_or, if_true, Set.mem_univ]
        · by_cases h2 : ρ.P (ρ.r e)
          · simp only [sC, h2, or_true, if_true, Set.mem_univ]
          · have := h e
            simp only [glue, h1, h2, if_false] at this
            simpa only [sC, h1, h2, or_self, if_false] using this
      · by_cases h1 : ρ.P e
        · have := h e
          simp only [glue, h1, if_true] at this
          simpa only [sA, h1, if_true] using this
        · simp only [sA, h1, if_false, Set.mem_univ]
      · by_cases h1 : ρ.P e
        · have := h (ρ.r e)
          have h2 := ρ.disj e h1
          simp only [glue, h2, ρ.r_invol, h1, if_true, if_false] at this
          simpa only [sB, h1, if_true] using this
        · simp only [sB, h1, if_false, Set.mem_univ]
    · rintro ⟨hC, hA, hB⟩ e
      by_cases h1 : ρ.P e
      · have := hA e
        simp only [sA, h1, if_true] at this
        simpa only [glue, h1, if_true] using this
      · by_cases h2 : ρ.P (ρ.r e)
        · have := hB (ρ.r e)
          simp only [sB, h2, if_true, ρ.r_invol] at this
          simpa only [glue, h1, h2, if_true, if_false] using this
        · have := hC e
          simp only [sC, h1, h2, or_self, if_false] at this
          simpa only [glue, h1, h2, if_false] using this
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have hA (e : ι) : μ (sA e) = if ρ.P e then μ (s e) else 1 := by
    by_cases h1 : ρ.P e <;> simp [sA, h1]
  have hB (e : ι) : μ (sB e) = if ρ.P e then μ (s (ρ.r e)) else 1 := by
    by_cases h1 : ρ.P e
    · simp only [sB, h1, if_true]
      exact (ρ.j_meas _).measure_preimage (hs _).nullMeasurableSet
    · simp [sB, h1]
  have hC (e : ι) : μ (sC e) = if ρ.P e ∨ ρ.P (ρ.r e) then 1 else μ (s e) := by
    by_cases h1 : ρ.P e ∨ ρ.P (ρ.r e) <;> simp [sC, h1]
  simp_rw [hA, hB, hC]
  have hre : ∏ e, (if ρ.P e then μ (s (ρ.r e)) else 1) =
      ∏ e, (if ρ.P (ρ.r e) then μ (s e) else 1) := by
    have := Equiv.prod_comp (Function.Involutive.toPerm ρ.r ρ.r_invol)
      (fun e => if ρ.P (ρ.r e) then μ (s e) else 1)
    simpa only [Function.Involutive.coe_toPerm, ρ.r_invol] using this
  rw [hre, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h1 : ρ.P e
  · have h2 := ρ.disj e h1
    simp [h1, h2]
  · by_cases h2 : ρ.P (ρ.r e) <;> simp [h1, h2]

theorem measurePreserving_θ :
    MeasurePreserving ρ.θ (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  refine ⟨ρ.measurable_θ, ?_⟩
  let sw : (ι → G) × ((ι → G) × (ι → G)) → (ι → G) × ((ι → G) × (ι → G)) :=
    Prod.map id Prod.swap
  have hsw : Measurable sw := measurable_id.prodMap measurable_swap
  have hcomp : ρ.θ ∘ ρ.glue = ρ.glue ∘ sw := by
    funext ⟨C, A, B⟩
    exact ρ.θ_glue C A B
  have hswm : ((Measure.pi fun _ : ι => μ).prod
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ))).map sw =
      (Measure.pi fun _ : ι => μ).prod
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ)) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
      Measure.prod_swap]
  conv_lhs => rw [← ρ.map_glue]
  rw [Measure.map_map ρ.measurable_θ ρ.measurable_glue, hcomp,
    ← Measure.map_map ρ.measurable_glue hsw, hswm, ρ.map_glue]

/-- **Reflection positivity** of the product measure. -/
theorem rp_nonneg {F : (ι → G) → ℝ} (hm : Measurable F) (hb : ∃ K, ∀ X, |F X| ≤ K)
    (hF : ρ.Plus F) :
    0 ≤ ∫ X, F X * F (ρ.θ X) ∂(Measure.pi fun _ : ι => μ) := by
  obtain ⟨K, hK⟩ := hb
  let ν : Measure (ι → G) := Measure.pi fun _ : ι => μ
  let g : (ι → G) × ((ι → G) × (ι → G)) → ℝ := fun p => F (ρ.glue (p.1, p.2.1, p.2.1))
  have hint : (fun p => F (ρ.glue p) * F (ρ.θ (ρ.glue p))) =
      fun p : (ι → G) × ((ι → G) × (ι → G)) =>
        F (ρ.glue (p.1, p.2.1, p.2.1)) * F (ρ.glue (p.1, p.2.2, p.2.2)) := by
    funext ⟨C, A, B⟩
    rw [ρ.θ_glue, hF.glue_eq, hF.glue_eq ρ C B A]
  have hmeas : Measurable fun X => F X * F (ρ.θ X) := hm.mul (hm.comp ρ.measurable_θ)
  change 0 ≤ ∫ X, F X * F (ρ.θ X) ∂ν
  have hν : ν = (ν.prod (ν.prod ν)).map ρ.glue := ρ.map_glue.symm
  rw [hν, integral_map ρ.measurable_glue.aemeasurable hmeas.aestronglyMeasurable, hint]
  have hgm (f : ((ι → G) × ((ι → G) × (ι → G))) → (ι → G) × ((ι → G) × (ι → G)))
      (hf : Measurable f) : Measurable fun p => F (ρ.glue (f p)) :=
    hm.comp (ρ.measurable_glue.comp hf)
  have hprodm : Measurable fun p : (ι → G) × ((ι → G) × (ι → G)) =>
      F (ρ.glue (p.1, p.2.1, p.2.1)) * F (ρ.glue (p.1, p.2.2, p.2.2)) :=
    (hgm (fun p => (p.1, p.2.1, p.2.1)) (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))).mul
    (hgm (fun p => (p.1, p.2.2, p.2.2)) (measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
  have hI : Integrable (fun p : (ι → G) × ((ι → G) × (ι → G)) =>
      F (ρ.glue (p.1, p.2.1, p.2.1)) * F (ρ.glue (p.1, p.2.2, p.2.2))) (ν.prod (ν.prod ν)) := by
    refine Integrable.of_bound hprodm.aestronglyMeasurable (K * K)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hK _) (hK _) (abs_nonneg _) ((abs_nonneg _).trans (hK (ρ.glue p)))
  rw [integral_prod _ hI]
  refine integral_nonneg fun C => ?_
  change 0 ≤ ∫ q : (ι → G) × (ι → G),
    F (ρ.glue (C, q.1, q.1)) * F (ρ.glue (C, q.2, q.2)) ∂(ν.prod ν)
  rw [integral_prod_mul (fun A => F (ρ.glue (C, A, A))) (fun B => F (ρ.glue (C, B, B)))]
  exact mul_self_nonneg _

omit [IsProbabilityMeasure μ] in
theorem Plus.add {F H : (ι → G) → ℝ} (hF : ρ.Plus F) (hH : ρ.Plus H) (t : ℝ) :
    ρ.Plus fun X => F X + t * H X := fun X Y h => by
  change F X + t * H X = F Y + t * H Y
  rw [hF X Y h, hH X Y h]

/-- The reflection form is symmetric. -/
theorem rp_symm {F H : (ι → G) → ℝ} (hF : Measurable F) (hH : Measurable H) :
    ∫ X, F X * H (ρ.θ X) ∂(Measure.pi fun _ : ι => μ) =
      ∫ X, H X * F (ρ.θ X) ∂(Measure.pi fun _ : ι => μ) := by
  have hmeas : Measurable fun X => H X * F (ρ.θ X) := hH.mul (hF.comp ρ.measurable_θ)
  conv_rhs => rw [← ρ.measurePreserving_θ.map_eq]
  rw [integral_map ρ.measurable_θ.aemeasurable hmeas.aestronglyMeasurable]
  simp only [ρ.θ_θ, mul_comm]

/-- **Cauchy–Schwarz inequality** for the reflection form. -/
theorem rp_cs {F H : (ι → G) → ℝ} (hFm : Measurable F) (hHm : Measurable H)
    (hFb : ∃ K, ∀ X, |F X| ≤ K) (hHb : ∃ K, ∀ X, |H X| ≤ K)
    (hF : ρ.Plus F) (hH : ρ.Plus H) :
    (∫ X, F X * H (ρ.θ X) ∂(Measure.pi fun _ : ι => μ)) ^ 2 ≤
      (∫ X, F X * F (ρ.θ X) ∂(Measure.pi fun _ : ι => μ)) *
      (∫ X, H X * H (ρ.θ X) ∂(Measure.pi fun _ : ι => μ)) := by
  obtain ⟨K₁, hK₁⟩ := hFb
  obtain ⟨K₂, hK₂⟩ := hHb
  let ν : Measure (ι → G) := Measure.pi fun _ : ι => μ
  have hint {A B : (ι → G) → ℝ} (hA : Measurable A) (hB : Measurable B) (a b : ℝ)
      (ha : ∀ X, |A X| ≤ a) (hb : ∀ X, |B X| ≤ b) :
      Integrable (fun X => A X * B (ρ.θ X)) ν := by
    refine Integrable.of_bound (hA.mul (hB.comp ρ.measurable_θ)).aestronglyMeasurable (a * b)
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha X))
  have hFF := hint hFm hFm K₁ K₁ hK₁ hK₁
  have hFH := hint hFm hHm K₁ K₂ hK₁ hK₂
  have hHF := hint hHm hFm K₂ K₁ hK₂ hK₁
  have hHH := hint hHm hHm K₂ K₂ hK₂ hK₂
  have hquad (t : ℝ) : 0 ≤ (∫ X, H X * H (ρ.θ X) ∂ν) * (t * t) +
      (2 * ∫ X, F X * H (ρ.θ X) ∂ν) * t + ∫ X, F X * F (ρ.θ X) ∂ν := by
    have hpos := ρ.rp_nonneg (F := fun X => F X + t * H X) (hFm.add (hHm.const_mul t))
      ⟨K₁ + |t| * K₂, fun X => (abs_add_le _ _).trans (add_le_add (hK₁ X) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK₂ X) (abs_nonneg _)))⟩
      (hF.add ρ hH t)
    have hexp : (fun X => (F X + t * H X) * (F (ρ.θ X) + t * H (ρ.θ X))) =
        fun X => F X * F (ρ.θ X) + t * (F X * H (ρ.θ X)) + t * (H X * F (ρ.θ X)) +
          t * t * (H X * H (ρ.θ X)) := by
      funext X; ring
    change 0 ≤ ∫ X, (F X + t * H X) * (F (ρ.θ X) + t * H (ρ.θ X)) ∂ν at hpos
    rw [hexp, integral_add (f := fun X => F X * F (ρ.θ X) + t * (F X * H (ρ.θ X)) +
        t * (H X * F (ρ.θ X))) (g := fun X => t * t * (H X * H (ρ.θ X)))
        ((hFF.add (hFH.const_mul t)).add (hHF.const_mul t)) (hHH.const_mul (t * t)),
      integral_add (f := fun X => F X * F (ρ.θ X) + t * (F X * H (ρ.θ X)))
        (g := fun X => t * (H X * F (ρ.θ X))) (hFF.add (hFH.const_mul t)) (hHF.const_mul t),
      integral_add (f := fun X => F X * F (ρ.θ X)) (g := fun X => t * (F X * H (ρ.θ X)))
        hFF (hFH.const_mul t), integral_const_mul, integral_const_mul,
      integral_const_mul, ← ρ.rp_symm hFm hHm] at hpos
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  change _ ≤ (∫ X, F X * F (ρ.θ X) ∂ν) * (∫ X, H X * H (ρ.θ X) ∂ν)
  change (∫ X, F X * H (ρ.θ X) ∂ν) ^ 2 ≤ _
  nlinarith

end Reflection
end YangMills.RG.ReflPos

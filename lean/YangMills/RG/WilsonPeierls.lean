import YangMills.RG.WilsonPlaquetteSplit
import YangMills.RG.ConcreteGaugeRGHaarFixedPoint

/-!
# A finite-volume Wilson Peierls bound with the partition function included

The lower bound on Z integrates over an explicit product of small link
balls. Its entropy cost depends on the number of links. No independence
of plaquettes under the interacting law is assumed.
-/

noncomputable section
namespace YangMills.RG.Plaquette
open MeasureTheory GaugeConfig
variable {n d L : ℕ} [NeZero n] [NeZero d] [NeZero L]

abbrev law (d L n : ℕ) [NeZero d] [NeZero L] [NeZero n] (b : ℝ) :=
  wilsonGibbsMeasure (d := d) (N := L) n b
def W (β : ℝ) (x : Links d L n) := Real.exp (-β * action (gaugeConfigEquiv x))
def Z (d L n : ℕ) [NeZero d] [NeZero L] [NeZero n] (β : ℝ) :=
  ∫ x, W β x ∂productLaw d L n

theorem W_int (β : ℝ) : Integrable (W β) (productLaw d L n) := by
  letI := instSecondCountableSUN n
  have hc : Continuous (W (d:=d) (L:=L) (n:=n) β) := (continuous_const.mul action_cont).rexp
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem law_integral (b : ℝ) (F : Config d L n → ℝ) :
    ∫ A, F A ∂law d L n b =
      (∫ x, F (gaugeConfigEquiv x) * W (-b) x ∂productLaw d L n) / Z d L n (-b) := by
  let c := Real.exp (-b * (Fintype.card (ConcretePlaquette d L) * (n : ℝ)))
  have he (x : Links d L n) :
      Real.exp (-b * wilsonAction (fundamentalObservable n) (gaugeConfigEquiv x)) =
        W (-b) x * c := by
    unfold W c
    rw [← Real.exp_add]
    congr 1
    unfold action cost wilsonAction
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring_nf
    rfl
  unfold law wilsonGibbsMeasure
  rw [integral_gibbsMeasure_eq_div, partitionFunction,
    show gaugeMeasureFrom (d := d) (N := L) (sunHaarProb n) =
      Measure.map gaugeConfigMEquiv (productLaw d L n) from rfl, integral_map_equiv, integral_map_equiv]
  change ((∫ x, F (gaugeConfigEquiv x) *
      Real.exp (-b * wilsonAction (fundamentalObservable n) (gaugeConfigEquiv x)) ∂productLaw d L n) /
    (∫ x, Real.exp (-b * wilsonAction (fundamentalObservable n) (gaugeConfigEquiv x))
      ∂productLaw d L n)) = _
  simp_rw [he, ← mul_assoc, integral_mul_const]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

theorem Z_lower (d L n : ℕ) [NeZero d] [NeZero L] [NeZero n] {β : ℝ} (hb : 0 ≤ β) (ρ : ℝ) :
    ballMass n ρ ^ Fintype.card (PosEdge d L) *
      Real.exp (-β * (Fintype.card (ConcretePlaquette d L) * (8*ρ^2))) ≤ Z d L n β := by
  have hm : MeasurableSet (smallLinks d L n ρ) :=
    MeasurableSet.univ_pi (fun _ => (isOpen_lt radius_cont continuous_const).measurableSet)
  rw [← small_mass, ← smul_eq_mul, ← setIntegral_const]
  refine (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (W_int β).integrableOn
    hm (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (small_cost hx) (neg_nonpos.mpr hb)))).trans ?_
  exact setIntegral_le_integral (W_int β) (ae_of_all _ fun _ => (Real.exp_pos _).le)

theorem restricted_upper {β c : ℝ} (hb : 0 ≤ β) {D : Set (Config d L n)}
    (hmD : MeasurableSet D) (hc : ∀ A ∈ D, c ≤ action A) :
    (∫ x, D.indicator (1 : Config d L n → ℝ) (gaugeConfigEquiv x) *
      W β x ∂productLaw d L n) ≤ Real.exp (-β * c) := by
  let B := gaugeConfigEquiv ⁻¹' D
  have hm : MeasurableSet B := hmD.preimage measurable_gaugeConfigEquiv
  have h (x : Links d L n) : D.indicator (1 : Config d L n → ℝ)
      (gaugeConfigEquiv x) * W β x ≤ Real.exp (-β * c) := by
    by_cases hx : gaugeConfigEquiv x ∈ D
    · simpa only [Set.indicator_of_mem hx, Pi.one_apply, one_mul] using
        (show W β x ≤ _ from Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (hc _ hx) (neg_nonpos.mpr hb)))
    · rw [Set.indicator_of_notMem hx, zero_mul]
      positivity
  have hi : Integrable (fun x => D.indicator (1 : Config d L n → ℝ)
      (gaugeConfigEquiv x) * W β x) (productLaw d L n) := by
    convert (W_int β).indicator hm using 1
    ext x
    by_cases hx : gaugeConfigEquiv x ∈ D <;> simp [B, hx]
  simpa using integral_mono hi (integrable_const _) h

theorem action_tail {β c ρ : ℝ} (hb : 0 ≤ β) (hr : 0 < ρ) {D : Set (Config d L n)}
    (hmD : MeasurableSet D) (hc : ∀ A ∈ D, c ≤ action A) :
    (law d L n (-β)).real D ≤
      Real.exp (-β * (c - Fintype.card (ConcretePlaquette d L) * (8*ρ^2))) /
        ballMass n ρ ^ Fintype.card (PosEdge d L) := by
  rw [← integral_indicator_one hmD, law_integral, neg_neg]
  refine (div_le_div₀ (by positivity) (restricted_upper hb hmD hc)
    (mul_pos (pow_pos (ballMass_pos n hr) _) (Real.exp_pos _)) (Z_lower d L n hb ρ)).trans ?_
  rw [mul_sub, Real.exp_sub, div_div, mul_comm (ballMass n ρ ^ _)]

/-- All specified defects on the actual Gibbs measure. The parameter ρ is
the link radius used to pay for normalization. The repository takes the
energy to be +Re tr, hence the identity-centred sign is -β. -/
theorem peierls {β δ ρ : ℝ} (hb : 0 ≤ β) (hd : 0 ≤ δ) (hr : 0 < ρ)
    (S : Finset (ConcretePlaquette d L)) :
    (law d L n (-β)).real (bad n δ S) ≤
      Real.exp (-β * ((S.card : ℝ) * δ^2 / 2 -
        Fintype.card (ConcretePlaquette d L) * (8*ρ^2))) /
        ballMass n ρ ^ Fintype.card (PosEdge d L) :=
  action_tail hb hr (measurable_bad δ S) (fun _ hx => large_cost hd hx)

/-- For any nonempty S a positive choice of ρ works at every β. -/
theorem peierls_quarter {β δ ρ : ℝ} (hb : 0 ≤ β) (hd : 0 ≤ δ) (hr : 0 < ρ)
    (S : Finset (ConcretePlaquette d L))
    (hρ : Fintype.card (ConcretePlaquette d L) * (8*ρ^2) ≤ (S.card : ℝ) * δ^2 / 4) :
    (law d L n (-β)).real (bad n δ S) ≤
      Real.exp (-β * δ^2 / 4) ^ S.card / ballMass n ρ ^ Fintype.card (PosEdge d L) := by
  refine (peierls hb hd hr S).trans (div_le_div_of_nonneg_right ?_
    (pow_nonneg (ballMass_pos n hr).le _))
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  exact (mul_le_mul_of_nonpos_left (by linarith :
    (S.card : ℝ) * δ^2 / 4 ≤ (S.card : ℝ) * δ^2 / 2 -
      Fintype.card (ConcretePlaquette d L) * (8*ρ^2)) (neg_nonpos.mpr hb)).trans (le_of_eq (by ring))

/-- A radius independent of β and of the choice of nonempty defect set. -/
def linkRadius (d L : ℕ) (δ : ℝ) :=
  δ / (8 * ((Fintype.card (ConcretePlaquette d L) : ℝ) + 1))

omit [NeZero d] [NeZero L] in
theorem radius_budget {δ : ℝ} {S : Finset (ConcretePlaquette d L)} (hs : S.Nonempty) :
    Fintype.card (ConcretePlaquette d L) * (8*linkRadius d L δ ^ 2) ≤ (S.card : ℝ) * δ^2 / 4 := by
  let P : ℝ := Fintype.card (ConcretePlaquette d L)
  have hp : 0 ≤ P := by unfold P; positivity
  have hs' : (1 : ℝ) ≤ S.card := by exact_mod_cast hs.card_pos
  have hi : P * 8 / (8 * (P+1))^2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg P]
  calc
    _ = P * 8 / (8 * (P+1))^2 * δ^2 := by unfold linkRadius P; rw [div_pow]; ring
    _ ≤ 1 / 4 * δ^2 := mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg δ)]

theorem peierls_explicit {β δ : ℝ} (hb : 0 ≤ β) (hd : 0 < δ)
    {S : Finset (ConcretePlaquette d L)} (hs : S.Nonempty) :
    (law d L n (-β)).real (bad n δ S) ≤
      Real.exp (-β * δ^2 / 4) ^ S.card /
        ballMass n (linkRadius d L δ) ^ Fintype.card (PosEdge d L) :=
  peierls_quarter hb hd.le (by unfold linkRadius; positivity) S (radius_budget hs)

/-- Absorb the Haar normalization cost. If the number of defects dominates
fixed fractions of both counts, the two budgets can be met at fixed ρ, β
independent of volume. For sparse defects the budgets depend on volume. -/
theorem peierls_absorb {β δ ρ : ℝ} (hb : 0 ≤ β) (hd : 0 ≤ δ) (hr : 0 < ρ)
    (S : Finset (ConcretePlaquette d L))
    (hρ : Fintype.card (ConcretePlaquette d L) * (8*ρ^2) ≤ (S.card : ℝ) * δ^2 / 4)
    (hβ : Fintype.card (PosEdge d L) * (-Real.log (ballMass n ρ)) ≤
      (S.card : ℝ) * (β * δ^2 / 8)) :
    (law d L n (-β)).real (bad n δ S) ≤ Real.exp (-β * δ^2 / 8) ^ S.card := by
  refine (peierls_quarter hb hd hr S hρ).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_log (ballMass_pos n hr), ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  linarith

/-- At least m large plaquettes, with no prescribed locations. -/
def many (n : ℕ) (δ : ℝ) (m : ℕ) : Set (Config d L n) :=
  ⋃ S : Finset (ConcretePlaquette d L), ⋃ (_ : m ≤ S.card), bad n δ S

theorem measurable_many (δ : ℝ) (m : ℕ) :
    MeasurableSet (many (d:=d) (L:=L) n δ m) :=
  MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => measurable_bad δ S

/-- A volume-independent rate when m dominates a fixed positive fraction
of both the link and face counts. This controls the entire event directly,
without summing the estimates for the individual locations. -/
theorem peierls_density {β δ ρ θ : ℝ} (hb : 0 ≤ β) (hd : 0 ≤ δ) (hr : 0 < ρ)
    (m : ℕ)
    (hp : Fintype.card (ConcretePlaquette d L) * θ ≤ (m : ℝ))
    (he : Fintype.card (PosEdge d L) * θ ≤ (m : ℝ))
    (hρ : 8*ρ^2 ≤ θ * (δ^2 / 4))
    (hβ : -Real.log (ballMass n ρ) ≤ θ * (β * δ^2 / 8)) :
    (law d L n (-β)).real (many n δ m) ≤ Real.exp (-β * δ^2 / 8) ^ m := by
  have hc : ∀ A ∈ many (d:=d) (L:=L) n δ m, (m:ℝ) * δ^2 / 2 ≤ action A := by
    intro A h
    obtain ⟨S, hS⟩ := Set.mem_iUnion.mp h
    obtain ⟨hs,ha⟩ := Set.mem_iUnion.mp hS
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (m:ℝ) ≤ S.card)
        (sq_nonneg _)) (by norm_num)) (large_cost hd ha)
  have pay {p a b : ℝ} (h : p * θ ≤ (m:ℝ)) (h' : a ≤ θ * b) (h1 : 0 ≤ p) (h2 : 0 ≤ b) :
      p * a ≤ (m:ℝ) * b := (mul_le_mul_of_nonneg_left h' h1).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h h2)
  have hp' := mul_le_mul_of_nonneg_left (pay hp hρ (by positivity) (by positivity)) hb
  have he' := pay he hβ (by positivity) (by positivity)
  refine (action_tail hb hr (measurable_many _ _) hc).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_log (ballMass_pos n hr),
    ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  linarith

end YangMills.RG.Plaquette

import YangMills.RG.WilsonPeierls

/-!
# The positive repository coupling for even rank parameter and even side

Multiply each link in direction j by (-I) raised to the sum of the
coordinates preceding j. On an even torus every oriented plaquette then
picks up -I. Haar invariance conjugates the two Wilson laws exactly.
-/

noncomputable section
namespace YangMills.RG.Plaquette
open MeasureTheory GaugeConfig
open scoped Matrix.Norms.Frobenius
variable {n d L : ℕ}

def flip (hn : Even n) : SU n :=
  ⟨-1, by simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.det_neg,
    hn.neg_one_pow]⟩

theorem flip_central (hn : Even n) (x : SU n) : Commute (flip hn) x := by
  show flip hn * x = x * flip hn
  apply Subtype.ext
  change (-1 : Mat n) * x.val = x.val * (-1)
  simp

theorem flip_squared (hn : Even n) : flip hn ^ 2 = 1 := by
  rw [sq]
  apply Subtype.ext
  change (-1 : Mat n) * (-1) = 1
  simp

theorem flip_radius (hn : Even n) (x : SU n) : radius (flip hn * x) = ‖x.val + 1‖ := by
  change ‖(-1 : Mat n) * x.val - 1‖ = _
  rw [neg_mul, one_mul, ← neg_add', norm_neg]

theorem flip_tr [NeZero n] (hn : Even n) (x : SU n) :
    fundamentalObservable n (flip hn * x) = -fundamentalObservable n x := by
  change ((-1 : Mat n) * x.val).trace.re = -x.val.trace.re
  simp

section
variable {G : Type*} [Group G]

def phase (c : G) (s : FinBox d L) (i : Fin d) : G :=
  c ^ (∑ j : Fin d, if j < i then (s j).val else 0)

variable [NeZero L]

theorem phase_unchanged (c : G) (s : FinBox d L) {i j : Fin d} (h : i < j) :
    phase c (s.shift j) i = phase c s i := by
  unfold phase
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · simp [hk, h.not_gt]
  · simp [FinBox.shift, hk]

theorem phase_shift (c : G) (hc : c ^ 2 = 1) (hL : Even L)
    (s : FinBox d L) {i j : Fin d} (h : i < j) :
    phase c (s.shift i) j = c * phase c s j := by
  have he : c ^ ((s.shift i) i).val = c * c ^ (s i).val := by
    simp only [FinBox.shift, ↓reduceIte, ← pow_succ']
    by_cases hw : (s i).val + 1 = L
    · rw [hw, Nat.mod_self, pow_zero]
      obtain ⟨m, hm⟩ := hL
      rw [hm, ← two_mul, pow_mul, hc, one_pow]
    · rw [Nat.mod_eq_of_lt (by have := (s i).isLt; omega)]
  unfold phase
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (s := Finset.univ) (fun k => if k < j then (s k).val else 0)
      (Finset.mem_univ i), if_pos h, if_pos h, pow_add, pow_add, he, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun k hk => by simp [FinBox.shift, (Finset.mem_erase.mp hk).1]

theorem phase_cancel (a b c x y z w : G)
    (ha : ∀ t, Commute a t) (hb : ∀ t, Commute b t) (hc : ∀ t, Commute c t) :
    (a*x)*((c*b)*y)*(a*z)⁻¹*(b*w)⁻¹ = c*(x*y*z⁻¹*w⁻¹) := by
  rw [← mul_assoc, ← ((hc (a*x)).mul_left (hb (a*x))).eq,
    mul_inv_rev, mul_inv_rev]
  calc
    _ = c * (b * ((a * (x*y*z⁻¹)) * a⁻¹ * w⁻¹) * b⁻¹) := by group
    _ = _ := by
      rw [(ha (x*y*z⁻¹)).eq, mul_inv_cancel_right, (hb _).eq, mul_inv_cancel_right]

end

variable [NeZero n] [NeZero d] [NeZero L]

def twist (d L : ℕ) (hn : Even n) : Links d L n :=
  fun e => phase (flip hn) e.val.source e.val.dir

omit [NeZero n] in
theorem twist_hol (hn : Even n) (hL : Even L) (x : Links d L n) (p : ConcretePlaquette d L) :
    plaquetteHolonomy (gaugeConfigEquiv (twist d L hn * x)) p =
      flip hn * plaquetteHolonomy (gaugeConfigEquiv x) p := by
  simp only [links_hol, Pi.mul_apply, twist]
  rw [phase_unchanged _ _ p.hlt, phase_shift _ (flip_squared hn) hL _ p.hlt]
  exact phase_cancel _ _ _ _ _ _ _ (fun t => (flip_central hn t).pow_left _)
    (fun t => (flip_central hn t).pow_left _) (flip_central hn)

theorem twist_action (hn : Even n) (hL : Even L) (x : Links d L n) :
    wilsonAction (fundamentalObservable n) (gaugeConfigEquiv (twist d L hn * x)) =
      -wilsonAction (fundamentalObservable n) (gaugeConfigEquiv x) := by
  change (∑ p : ConcretePlaquette d L, fundamentalObservable n
    (plaquetteHolonomy (gaugeConfigEquiv (twist d L hn * x)) p)) =
    -∑ p : ConcretePlaquette d L, fundamentalObservable n (plaquetteHolonomy (gaugeConfigEquiv x) p)
  simp_rw [twist_hol hn hL, flip_tr, Finset.sum_neg_distrib]

theorem raw_integral (b : ℝ) (F : Config d L n → ℝ) :
    ∫ A, F A ∂law d L n b =
      (∫ x, F (gaugeConfigEquiv x) *
        Real.exp (-b * wilsonAction (fundamentalObservable n) (gaugeConfigEquiv x)) ∂productLaw d L n) /
      (∫ x, Real.exp (-b * wilsonAction (fundamentalObservable n) (gaugeConfigEquiv x))
        ∂productLaw d L n) := by
  unfold law wilsonGibbsMeasure
  rw [integral_gibbsMeasure_eq_div, partitionFunction,
    show gaugeMeasureFrom (d := d) (N := L) (sunHaarProb n) =
      Measure.map gaugeConfigMEquiv (productLaw d L n) from rfl, integral_map_equiv, integral_map_equiv]
  rfl

theorem twist_integral (hn : Even n) (hL : Even L) (b : ℝ) (F G : Config d L n → ℝ)
    (h : ∀ x : Links d L n, F (gaugeConfigEquiv (twist d L hn * x)) = G (gaugeConfigEquiv x)) :
    ∫ A, F A ∂law d L n b = ∫ A, G A ∂law d L n (-b) := by
  letI := instSecondCountableSUN n
  letI := instIsMulLeftInvariantSunHaarProb n
  letI : (productLaw d L n).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant (fun _ : PosEdge d L => sunHaarProb n)
  have hchange (H : Links d L n → ℝ) :
      ∫ x, H x ∂productLaw d L n = ∫ x, H (twist d L hn * x) ∂productLaw d L n :=
    (integral_mul_left_eq_self H _).symm
  rw [raw_integral, raw_integral]
  conv_lhs =>
    arg 1
    rw [hchange]
  conv_lhs =>
    arg 2
    rw [hchange]
  simp_rw [h, twist_action hn hL, neg_mul_neg, neg_neg]

theorem twist_event (hn : Even n) (hL : Even L) (b : ℝ) {D E : Set (Config d L n)}
    (hd : MeasurableSet D) (he : MeasurableSet E)
    (h : ∀ x : Links d L n, gaugeConfigEquiv (twist d L hn * x) ∈ D ↔ gaugeConfigEquiv x ∈ E) :
    (law d L n b).real D = (law d L n (-b)).real E := by
  rw [← integral_indicator_one hd, ← integral_indicator_one he]
  apply twist_integral hn hL
  intro x
  by_cases hx : gaugeConfigEquiv x ∈ E
  · rw [Set.indicator_of_mem ((h x).mpr hx), Set.indicator_of_mem hx]
    rfl
  · rw [Set.indicator_of_notMem (mt (h x).mp hx), Set.indicator_of_notMem hx]

def antiBad (n : ℕ) (δ : ℝ) (S : Finset (ConcretePlaquette d L)) : Set (Config d L n) :=
  {A | ∀ p ∈ S, δ ≤ ‖(plaquetteHolonomy A p).val + 1‖}

theorem measurable_antiBad (δ : ℝ) (S : Finset (ConcretePlaquette d L)) :
    MeasurableSet (antiBad n δ S) := by
  have hc : Continuous (fun x : SU n => ‖x.val + 1‖) :=
    (continuous_subtype_val.add continuous_const).norm
  have h : antiBad n δ S =
      ⋂ p ∈ S, {A : Config d L n | δ ≤ ‖(plaquetteHolonomy A p).val + 1‖} := by
    ext; simp [antiBad]
  rw [h]
  exact MeasurableSet.biInter S.countable_toSet fun p _ =>
    measurableSet_le measurable_const (hc.measurable.comp (measurable_plaquetteHolonomy p))

omit [NeZero n] in
theorem antiBad_twist (hn : Even n) (hL : Even L) (δ : ℝ)
    (S : Finset (ConcretePlaquette d L)) (x : Links d L n) :
    gaugeConfigEquiv (twist d L hn * x) ∈ antiBad n δ S ↔ gaugeConfigEquiv x ∈ bad n δ S := by
  simp only [antiBad, bad, Set.mem_setOf, ← flip_radius hn, twist_hol hn hL,
    ← mul_assoc, ← sq, flip_squared, one_mul]

/-- At positive repository coupling, the preferred plaquette for even n
is -I. The bound is normalized and applies in any lattice dimension. -/
theorem peierls_positive (hn : Even n) (hL : Even L) {β δ : ℝ}
    (hb : 0 ≤ β) (hd : 0 < δ) {S : Finset (ConcretePlaquette d L)} (hs : S.Nonempty) :
    (law d L n β).real (antiBad n δ S) ≤
      Real.exp (-β * δ^2 / 4) ^ S.card /
        ballMass n (linkRadius d L δ) ^ Fintype.card (PosEdge d L) := by
  rw [twist_event hn hL β (measurable_antiBad δ S) (measurable_bad δ S) (antiBad_twist hn hL δ S)]
  exact peierls_explicit hb hd hs

def antiMany (n : ℕ) (δ : ℝ) (m : ℕ) : Set (Config d L n) :=
  ⋃ S : Finset (ConcretePlaquette d L), ⋃ (_ : m ≤ S.card), antiBad n δ S

theorem peierls_positive_density (hn : Even n) (hL : Even L)
    {β δ ρ θ : ℝ} (hb : 0 ≤ β) (hd : 0 ≤ δ) (hr : 0 < ρ)
    (m : ℕ)
    (hp : Fintype.card (ConcretePlaquette d L) * θ ≤ (m : ℝ))
    (he : Fintype.card (PosEdge d L) * θ ≤ (m : ℝ))
    (hρ : 8*ρ^2 ≤ θ * (δ^2 / 4))
    (hβ : -Real.log (ballMass n ρ) ≤ θ * (β * δ^2 / 8)) :
    (law d L n β).real (antiMany n δ m) ≤ Real.exp (-β * δ^2 / 8) ^ m := by
  have hm : MeasurableSet (antiMany (d:=d) (L:=L) n δ m) :=
    MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => measurable_antiBad δ S
  refine (twist_event hn hL β hm (measurable_many δ m) ?_).le.trans
    (peierls_density hb hd hr m hp he hρ hβ)
  intro x
  simp only [antiMany, many, Set.mem_iUnion, antiBad_twist hn hL]

end YangMills.RG.Plaquette

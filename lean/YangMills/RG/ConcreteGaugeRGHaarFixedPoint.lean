/- Copyright (c) 2026 Lluis Eriksson. All rights reserved.
Released under the GNU Affero General Public License v3.0
as described in the file LICENSE.
Authors: Lluis Eriksson -/
import Mathlib
import YangMills.RG.ConcreteGaugeRGStep
import YangMills.RG.ConcreteGaugeRGFidelity
import YangMills.L1_GibbsMeasure.SupportFactorization
import YangMills.L1_GibbsMeasure.TwoPlaquetteCorrelator

/-!
# The Haar fixed point of the concrete gauge RG and the effective action at
# every scale (spine M3-A, hRpoly producer side)

The `hRpoly` obligation is a bound on the per-scale remainders of the ACTUAL
gauge RG operator.  The repository's concrete RG operator is the decimation
`blockMap M : GaugeConfig d (2M) G → GaugeConfig d M G`
(`ConcreteGaugeRGStep.lean`), its effective measures are literal pushforwards
(`effectiveMeasure`, `towerMeasure`), and the produced UV remainders are
`concreteRsc`.  Until this module NOTHING was proved about what that
pushforward does to the genuine measures `gaugeMeasureFrom` / `gibbsMeasure` /
`wilsonGibbsMeasure` beyond probability preservation: no stage of the tower
was known to have a density, so no "effective action" (the object whose
polymer activities `hRpoly` is about) existed as a mathematical object.

## What is proved here (all for the real types)

1. **Haar fixed point** — `effectiveMeasure_gaugeMeasureFrom`,
   `towerMeasure_gaugeMeasureFrom`, SU(N) forms `effectiveMeasure_sunHaar`,
   `towerMeasure_sunHaar`: for a left-invariant probability measure `μ` on the
   gauge group, `(blockMap M)_* (gaugeMeasureFrom μ) = gaugeMeasureFrom μ`
   exactly, at every stage of the tower.  Mechanism: each coarse edge reads
   two fine edges, the two fine-edge families are injective with disjoint
   ranges (`fineEdgeAPos_injective`, `fineEdgeBPos_injective`,
   `fineEdgeAPos_ne_fineEdgeBPos` — parity of the source coordinate), and the
   convolution square of an invariant probability measure is itself
   (`map_mul_prod_self`, applied on the product group of coarse edges).
2. **Haar sandwich at every scale** — `towerMeasure_gibbs_sandwich`,
   `towerMeasure_wilsonGibbs_sandwich`: every stage `k` of the concrete tower
   of the Wilson Gibbs measure lies between `e^{-2c}·Haar_k` and
   `e^{2c}·Haar_k`, `c = |β|·N_c·#plaquettes(finest lattice)`.
3. **Existence of the effective action** —
   `exists_effectiveAction_towerMeasure_wilsonGibbs`: the stage-`k` measure is
   `e^{-S_k}·Haar_k` for a measurable `S_k` with `|S_k| ≤ 2c` EVERYWHERE.
4. **A proved bound on the produced UV remainder** —
   `abs_concreteRsc_wilsonGibbs_le`: `|concreteRsc … f t k| ≤ 12(e^{2c} − 1)`
   for bounded measurable `f` and separation index `t ≥ 1`; and
   `concreteRsc_wilsonGibbs_beta_zero`: the remainders vanish identically at
   `β = 0`.

## Honest scope (binding)

* This does NOT discharge `hRpoly`.  The `hRpoly` shape is
  `|R_{t,k}| ≤ A·e^{-c₀t}·g_k^{κ₀}` with constants UNIFORM IN THE VOLUME.  The
  bound (4) has NO decay in `t`, NO coupling-flow factor, and its constant
  `c = |β|·N_c·#plaquettes` GROWS WITH THE VOLUME: it is small only for
  `|β| ≪ 1/#plaquettes`, a regime that is empty in the thermodynamic limit.
  It is a fixed-volume continuity statement at the infinite-coupling fixed
  point, nothing more.
* The effective action `S_k` of (3) is obtained as a Radon–Nikodym
  logarithm.  No locality, no polymer representation, and no volume-uniform
  bound on `S_k` is proved; those ARE the analytic content of `hRpoly`
  (Bałaban's small-field/large-field analysis).  What (3) removes is the
  prior question of whether the object exists at all for the concrete
  decimation.
* (1) holds at `β = 0` (infinite coupling), the opposite end from the
  weak-coupling/continuum regime.  It is the exact base point of the
  perturbation in (2)–(4).
* `concreteRsc_wilsonGibbs_beta_zero` is stated for `t ≥ 1` only: at `t = 0`
  the ray correlator may select touching plaquettes, whose independence under
  Haar is true but not proved here.
* No witness of any gate (`NontrivialConcreteRGWilsonBridge`,
  `PhysicalTerminalScaleWilsonGate`) is provided or claimed.
* Lattice-side (M3) only; M4/M5 untouched.  Clay distance ~0% (<0.1%),
  unchanged.

Oracle target: `[propext, Classical.choice, Quot.sound]`. No sorry, no axioms.
-/

open scoped BigOperators ENNReal

namespace YangMills.RG

open YangMills MeasureTheory GaugeConfig

section AbstractProductPushforward

theorem pi_map_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (c : κ → ι) (hc : Function.Injective c) :
    Measure.map (fun x : ι → X => x ∘ c) (Measure.pi fun _ : ι => μ)
      = Measure.pi fun _ : κ => μ := by
  classical
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  have hmeas : Measurable (fun x : ι → X => x ∘ c) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ι → Set X := fun j => if h : ∃ k, c k = j then s h.choose else Set.univ
  have ht : ∀ k, t (c k) = s k := by
    intro k
    have h : ∃ k', c k' = c k := ⟨k, rfl⟩
    show (if h : ∃ k', c k' = c k then s h.choose else Set.univ) = s k
    rw [dif_pos h, hc h.choose_spec]
  have hpre : (fun x : ι → X => x ∘ c) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Function.comp]
    constructor
    · intro h j
      by_cases hj : ∃ k, c k = j
      · obtain ⟨k, rfl⟩ := hj
        rw [ht]
        exact h k
      · show x j ∈ (if h : ∃ k, c k = j then s h.choose else Set.univ)
        rw [dif_neg hj]
        exact Set.mem_univ _
    · intro h k
      rw [← ht k]
      exact h (c k)
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image c))]
  · rw [Finset.prod_image (fun x _ y _ h => hc h)]
    exact Finset.prod_congr rfl fun k _ => by rw [ht]
  · intro j _ hj
    have hj' : ¬ ∃ k, c k = j := by
      simpa using hj
    show μ (if h : ∃ k, c k = j then s h.choose else Set.univ) = 1
    rw [dif_neg hj']
    exact measure_univ

theorem pi_sum_map_sumPiEquivProdPi {κ : Type*} [Fintype κ]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    Measure.map (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ κ => X))
        (Measure.pi fun _ : κ ⊕ κ => μ)
      = (Measure.pi fun _ : κ => μ).prod (Measure.pi fun _ : κ => μ) := by
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  refine Measure.pi_eq (fun s hs => ?_)
  rw [MeasurableEquiv.map_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_preimage_univ_pi, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type]

theorem map_mul_prod_self {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
    (ν : Measure H) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
    Measure.map (fun p : H × H => p.1 * p.2) (ν.prod ν) = ν := by
  have h := (measurePreserving_prod_mul ν ν).map_eq
  have h2 : (fun p : H × H => p.1 * p.2)
      = Prod.snd ∘ (fun z : H × H => (z.1, z.1 * z.2)) := rfl
  rw [h2, ← Measure.map_map measurable_snd
    (measurable_fst.prodMk (measurable_fst.mul measurable_snd)), h,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- The abstract block-product pushforward. -/
theorem pi_map_blockProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (a b : κ → ι) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ k k', a k ≠ b k') :
    Measure.map (fun (x : ι → H) (k : κ) => x (a k) * x (b k))
        (Measure.pi fun _ : ι => μ)
      = Measure.pi fun _ : κ => μ := by
  have hc : Function.Injective (Sum.elim a b) := by
    rintro (k | k) (k' | k') h
    · exact congrArg _ (ha h)
    · exact absurd h (hab k k')
    · exact absurd h.symm (hab k' k)
    · exact congrArg _ (hb h)
  have hfac : (fun (x : ι → H) (k : κ) => x (a k) * x (b k))
      = ((fun p : (κ → H) × (κ → H) => p.1 * p.2) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ κ => H))) ∘
        (fun x : ι → H => x ∘ Sum.elim a b) := by
    funext x k
    rfl
  have hm1 : Measurable (fun x : ι → H => x ∘ Sum.elim a b) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hm2 : Measurable (fun p : (κ → H) × (κ → H) => p.1 * p.2) :=
    measurable_fst.mul measurable_snd
  rw [hfac, ← Measure.map_map (hm2.comp (MeasurableEquiv.measurable _)) hm1,
    pi_map_comp_injective μ _ hc, ← Measure.map_map hm2 (MeasurableEquiv.measurable _),
    pi_sum_map_sumPiEquivProdPi μ, map_mul_prod_self]


end AbstractProductPushforward

section HaarFixedPoint

variable {d : ℕ} [NeZero d] {G : Type*} [Group G] [MeasurableSpace G]

omit [NeZero d] in
/-- Coordinates of the odd fine site `2y + eᵢ` (no wrap: `2y_i + 1 < 2M`). -/
theorem shift_coarseSiteEmbed_val {M : ℕ} [NeZero M] (y : FinBox d M)
    (i j : Fin d) :
    (((coarseSiteEmbed y).shift i) j : ℕ)
      = if j = i then 2 * (y j : ℕ) + 1 else 2 * (y j : ℕ) := by
  have hlt := (y j).isLt
  by_cases hj : j = i
  · subst hj
    simp only [FinBox.shift, coarseSiteEmbed, if_true]
    exact Nat.mod_eq_of_lt (by omega)
  · simp [FinBox.shift, coarseSiteEmbed, hj]

omit [NeZero d] in
/-- Positive edges are determined by source and direction. -/
theorem posEdge_ext {N : ℕ} {e e' : PosEdge d N}
    (hs : e.1.source = e'.1.source) (hd : e.1.dir = e'.1.dir) : e = e' := by
  obtain ⟨⟨s, i, b⟩, hb⟩ := e
  obtain ⟨⟨s', i', b'⟩, hb'⟩ := e'
  simp only at hb hb' hs hd
  subst hb hb' hs hd
  rfl

/-- The first fine edge under a coarse positive edge, as a positive-edge
coordinate. -/
def fineEdgeAPos {M : ℕ} (e : PosEdge d M) : PosEdge d (2 * M) :=
  ⟨fineEdgeA e.1.source e.1.dir, rfl⟩

/-- The second fine edge under a coarse positive edge, as a positive-edge
coordinate. -/
def fineEdgeBPos {M : ℕ} [NeZero M] (e : PosEdge d M) : PosEdge d (2 * M) :=
  ⟨fineEdgeB e.1.source e.1.dir, rfl⟩

theorem fineEdgeAPos_injective {M : ℕ} :
    Function.Injective (fineEdgeAPos (d := d) (M := M)) := by
  intro e e' h
  have hs : coarseSiteEmbed e.1.source = coarseSiteEmbed e'.1.source :=
    congrArg (fun x : PosEdge d (2 * M) => x.1.source) h
  have hd : e.1.dir = e'.1.dir :=
    congrArg (fun x : PosEdge d (2 * M) => x.1.dir) h
  exact posEdge_ext (coarseSiteEmbed_injective hs) hd

omit [NeZero d] in
theorem fineEdgeBPos_injective {M : ℕ} [NeZero M] :
    Function.Injective (fineEdgeBPos (d := d) (M := M)) := by
  intro e e' h
  have hd : e.1.dir = e'.1.dir :=
    congrArg (fun x : PosEdge d (2 * M) => x.1.dir) h
  have hs : (coarseSiteEmbed e.1.source).shift e.1.dir
      = (coarseSiteEmbed e'.1.source).shift e'.1.dir :=
    congrArg (fun x : PosEdge d (2 * M) => x.1.source) h
  refine posEdge_ext ?_ hd
  funext j
  have hj := congrArg (fun z : FinBox d (2 * M) => (z j : ℕ)) hs
  simp only [shift_coarseSiteEmbed_val, ← hd] at hj
  apply Fin.ext
  split_ifs at hj <;> omega

omit [NeZero d] in
/-- **The two fine-edge families are disjoint** (parity of the source
coordinate along the edge direction): no fine edge is used twice by the
decimation. -/
theorem fineEdgeAPos_ne_fineEdgeBPos {M : ℕ} [NeZero M]
    (e e' : PosEdge d M) : fineEdgeAPos e ≠ fineEdgeBPos e' := by
  intro h
  have hs : coarseSiteEmbed e.1.source
      = (coarseSiteEmbed e'.1.source).shift e'.1.dir :=
    congrArg (fun x : PosEdge d (2 * M) => x.1.source) h
  have hj := congrArg (fun z : FinBox d (2 * M) => (z e'.1.dir : ℕ)) hs
  simp only [shift_coarseSiteEmbed_val, if_true] at hj
  simp only [coarseSiteEmbed] at hj
  omega

omit [MeasurableSpace G] in
/-- Evaluation of the configuration built from positive-edge coordinates at
a positive edge. -/
theorem gaugeConfigEquiv_apply_pos {N : ℕ} [NeZero N] (x : PosEdge d N → G)
    (e : PosEdge d N) : (gaugeConfigEquiv x) e.1 = x e := by
  show posToFun x e.1 = x e
  unfold posToFun
  rw [dif_pos e.2]

omit [MeasurableSpace G] in
/-- **The decimation in positive-edge coordinates:** the block map is the
coordinatewise product of the two disjoint fine-edge families. -/
theorem blockMap_gaugeConfigEquiv (M : ℕ) [NeZero M]
    (x : PosEdge d (2 * M) → G) :
    blockMap M (gaugeConfigEquiv x)
      = gaugeConfigEquiv (fun e : PosEdge d M =>
          x (fineEdgeAPos e) * x (fineEdgeBPos e)) := by
  have hfun : (fun e : PosEdge d M =>
        (gaugeConfigEquiv x) (fineEdgeA e.1.source e.1.dir)
          * (gaugeConfigEquiv x) (fineEdgeB e.1.source e.1.dir))
      = fun e : PosEdge d M => x (fineEdgeAPos e) * x (fineEdgeBPos e) := by
    funext e
    rw [show fineEdgeA e.1.source e.1.dir = (fineEdgeAPos e).1 from rfl,
      show fineEdgeB e.1.source e.1.dir = (fineEdgeBPos e).1 from rfl,
      gaugeConfigEquiv_apply_pos, gaugeConfigEquiv_apply_pos]
  unfold blockMap
  rw [hfun]

/-- **THE HAAR FIXED POINT OF THE CONCRETE DECIMATION.**  For any
left-invariant probability measure `μ` on the gauge group (in particular the
Haar probability measure of a compact group), the product measure
`gaugeMeasureFrom μ` on the fine torus of side `2M` is pushed forward by the
fixed decimation `blockMap M` EXACTLY onto the product measure
`gaugeMeasureFrom μ` on the coarse torus of side `M`. -/
theorem effectiveMeasure_gaugeMeasureFrom (M : ℕ) [NeZero M] [MeasurableMul₂ G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    effectiveMeasure M (gaugeMeasureFrom (d := d) (N := 2 * M) μ)
      = gaugeMeasureFrom (d := d) (N := M) μ := by
  unfold effectiveMeasure gaugeMeasureFrom
  rw [Measure.map_map (measurable_blockMap M) measurable_gaugeConfigEquiv]
  have h : blockMap (d := d) (G := G) M ∘ gaugeConfigEquiv
      = gaugeConfigEquiv ∘ (fun (x : PosEdge d (2 * M) → G) (e : PosEdge d M) =>
          x (fineEdgeAPos e) * x (fineEdgeBPos e)) :=
    funext (blockMap_gaugeConfigEquiv M)
  have hΦ : Measurable (fun (x : PosEdge d (2 * M) → G) (e : PosEdge d M) =>
      x (fineEdgeAPos e) * x (fineEdgeBPos e)) :=
    measurable_pi_lambda _ fun e =>
      (measurable_pi_apply _).mul (measurable_pi_apply _)
  rw [h, ← Measure.map_map measurable_gaugeConfigEquiv hΦ,
    pi_map_blockProduct μ fineEdgeAPos fineEdgeBPos fineEdgeAPos_injective
      fineEdgeBPos_injective fineEdgeAPos_ne_fineEdgeBPos]

/-- One tower step fixes the product (Haar) measure — clamp included. -/
theorem towerStepDown_gaugeMeasureFrom (M₀ : ℕ) [NeZero M₀] [MeasurableMul₂ G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∀ r : ℕ, towerStepDown M₀ r
        (gaugeMeasureFrom (d := d) (N := towerSize M₀ r) μ)
      = gaugeMeasureFrom (d := d) (N := towerSize M₀ (r - 1)) μ
  | 0 => rfl
  | m + 1 => effectiveMeasure_gaugeMeasureFrom (towerSize M₀ m) μ

/-- **The Haar measure is a fixed point of the whole multi-scale tower:**
every stage of the concrete tower started at the product measure IS the
product measure at that stage's scale. -/
theorem towerMeasure_gaugeMeasureFrom (M₀ : ℕ) [NeZero M₀] [MeasurableMul₂ G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (n k : ℕ) :
    towerMeasure M₀ n (gaugeMeasureFrom (d := d) (N := towerSize M₀ n) μ) k
      = gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k)) μ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [towerMeasure_succ, ih]
      exact towerStepDown_gaugeMeasureFrom M₀ μ (n - k)

end HaarFixedPoint

section AbstractSandwich

variable {α : Type*} [MeasurableSpace α]

/-- **Two-sided domination of an exponential tilt by a bounded exponent.**
If `|f| ≤ c` then the tilted probability measure is sandwiched between
`e^{-2c}·ν` and `e^{2c}·ν`. -/
theorem tilted_sandwich (ν : Measure α) [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    ENNReal.ofReal (Real.exp (-(2 * c))) • ν ≤ ν.tilted f ∧
      ν.tilted f ≤ ENNReal.ofReal (Real.exp (2 * c)) • ν := by
  have hup : ∀ x, Real.exp (f x) ≤ Real.exp c := fun x =>
    Real.exp_le_exp.mpr (le_of_abs_le (hc x))
  have hlo : ∀ x, Real.exp (-c) ≤ Real.exp (f x) := fun x =>
    Real.exp_le_exp.mpr (neg_le_of_abs_le (hc x))
  have hint : Integrable (fun x => Real.exp (f x)) ν := by
    refine (integrable_const (Real.exp c)).mono'
      (Real.measurable_exp.comp hf).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact hup x
  have hZup : ∫ x, Real.exp (f x) ∂ν ≤ Real.exp c := by
    have h := integral_mono hint (integrable_const (Real.exp c)) hup
    simpa using h
  have hZlo : Real.exp (-c) ≤ ∫ x, Real.exp (f x) ∂ν := by
    have h := integral_mono (integrable_const (Real.exp (-c))) hint hlo
    simpa using h
  have hZpos : 0 < ∫ x, Real.exp (f x) ∂ν := lt_of_lt_of_le (Real.exp_pos _) hZlo
  have hdup : ∀ x, Real.exp (f x) / ∫ y, Real.exp (f y) ∂ν ≤ Real.exp (2 * c) := by
    intro x
    rw [div_le_iff₀ hZpos]
    calc Real.exp (f x) ≤ Real.exp c := hup x
      _ = Real.exp (2 * c) * Real.exp (-c) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * c) * ∫ y, Real.exp (f y) ∂ν :=
          mul_le_mul_of_nonneg_left hZlo (Real.exp_pos _).le
  have hdlo : ∀ x, Real.exp (-(2 * c)) ≤ Real.exp (f x) / ∫ y, Real.exp (f y) ∂ν := by
    intro x
    rw [le_div_iff₀ hZpos]
    calc Real.exp (-(2 * c)) * ∫ y, Real.exp (f y) ∂ν
        ≤ Real.exp (-(2 * c)) * Real.exp c :=
          mul_le_mul_of_nonneg_left hZup (Real.exp_pos _).le
      _ = Real.exp (-c) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (f x) := hlo x
  unfold Measure.tilted
  constructor
  · rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hdlo x))
  · rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hdup x))

/-- **A two-sided sandwich by a probability measure is an honest bounded
action.**  If `e^{-c}·ν ≤ μ ≤ e^{c}·ν`, then `μ = e^{-S}·ν` for a measurable
`S` with `|S| ≤ c` EVERYWHERE. -/
theorem exists_boundedAction_of_sandwich (ν μ : Measure α)
    [IsProbabilityMeasure ν] {c : ℝ} (hc0 : 0 ≤ c)
    (hlo : ENNReal.ofReal (Real.exp (-c)) • ν ≤ μ)
    (hhi : μ ≤ ENNReal.ofReal (Real.exp c) • ν) :
    ∃ S : α → ℝ, Measurable S ∧ (∀ x, |S x| ≤ c) ∧
      μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (-(S x)))) := by
  classical
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hhi
  haveI : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt (hhi Set.univ) ?_⟩
    simp
  set ρ : α → ℝ≥0∞ := μ.rnDeriv ν with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv μ ν
  have hup : ρ ≤ᵐ[ν] fun _ => ENNReal.ofReal (Real.exp c) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hρm fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    exact hhi s
  have hdn : (fun _ => ENNReal.ofReal (Real.exp (-c))) ≤ᵐ[ν] ρ := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
      fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    exact hlo s
  let good : Set α := {x | ENNReal.ofReal (Real.exp (-c)) ≤ ρ x} ∩
    {x | ρ x ≤ ENNReal.ofReal (Real.exp c)}
  have hgood : MeasurableSet good :=
    (measurableSet_le measurable_const hρm).inter (measurableSet_le hρm measurable_const)
  refine ⟨fun x => if x ∈ good then -Real.log (ρ x).toReal else 0, ?_, ?_, ?_⟩
  · exact Measurable.ite hgood
      ((Real.measurable_log.comp (ENNReal.measurable_toReal.comp hρm)).neg)
      measurable_const
  · intro x
    by_cases hx : x ∈ good
    · beta_reduce
      rw [if_pos hx, abs_neg]
      have htop : ρ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx.2
      have h1 : Real.exp (-c) ≤ (ρ x).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal htop).mp hx.1
      have h2 : (ρ x).toReal ≤ Real.exp c :=
        (ENNReal.le_ofReal_iff_toReal_le htop (Real.exp_pos _).le).mp hx.2
      have hpos : 0 < (ρ x).toReal := lt_of_lt_of_le (Real.exp_pos _) h1
      rw [abs_le]
      constructor
      · have := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at this
      · have := Real.log_le_log hpos h2
        rwa [Real.log_exp] at this
    · beta_reduce
      rw [if_neg hx, abs_zero]
      exact hc0
  · rw [← Measure.withDensity_rnDeriv_eq μ ν hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hup, hdn] with x hx1 hx2
    have hx : x ∈ good := ⟨hx2, hx1⟩
    have htop : ρ x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx1
    have h1 : Real.exp (-c) ≤ (ρ x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal htop).mp hx2
    have hpos : 0 < (ρ x).toReal := lt_of_lt_of_le (Real.exp_pos _) h1
    show μ.rnDeriv ν x
      = ENNReal.ofReal (Real.exp (-(if x ∈ good then -Real.log (ρ x).toReal else 0)))
    rw [if_pos hx, neg_neg, Real.exp_log hpos, ENNReal.ofReal_toReal htop]

end AbstractSandwich

section EffectiveAction

variable {d : ℕ} [NeZero d] {G : Type*} [Group G] [MeasurableSpace G]

/-- The decimation pushforward is monotone in the measure. -/
theorem effectiveMeasure_mono (M : ℕ) [NeZero M] [MeasurableMul₂ G]
    {μ ν : Measure (GaugeConfig d (2 * M) G)} (h : μ ≤ ν) :
    effectiveMeasure M μ ≤ effectiveMeasure M ν :=
  Measure.map_mono h (measurable_blockMap M)

/-- The decimation pushforward commutes with scalar multiples. -/
theorem effectiveMeasure_smul (M : ℕ) [NeZero M] (c : ℝ≥0∞)
    (μ : Measure (GaugeConfig d (2 * M) G)) :
    effectiveMeasure M (c • μ) = c • effectiveMeasure M μ :=
  Measure.map_smul c μ (blockMap M)

theorem towerStepDown_mono (M₀ : ℕ) [NeZero M₀] [MeasurableMul₂ G] :
    ∀ (r : ℕ) {μ ν : Measure (GaugeConfig d (towerSize M₀ r) G)}, μ ≤ ν →
      towerStepDown (d := d) (G := G) M₀ r μ ≤ towerStepDown M₀ r ν
  | 0, _, _, h => h
  | m + 1, _, _, h => effectiveMeasure_mono (towerSize M₀ m) h

theorem towerStepDown_smul (M₀ : ℕ) [NeZero M₀] (c : ℝ≥0∞) :
    ∀ (r : ℕ) (μ : Measure (GaugeConfig d (towerSize M₀ r) G)),
      towerStepDown (d := d) (G := G) M₀ r (c • μ) = c • towerStepDown M₀ r μ
  | 0, _ => rfl
  | m + 1, μ => effectiveMeasure_smul (towerSize M₀ m) c μ

/-- **Sandwich propagation along the tower.**  A two-sided domination of the
starting measure by multiples of the product (Haar) measure survives, with
the SAME constants, at every stage of the concrete decimation tower — because
the product measure is a fixed point of every step. -/
theorem towerMeasure_sandwich (M₀ : ℕ) [NeZero M₀] [MeasurableMul₂ G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (n : ℕ)
    (ν : Measure (GaugeConfig d (towerSize M₀ n) G)) (a b : ℝ≥0∞)
    (hlo : a • gaugeMeasureFrom (d := d) (N := towerSize M₀ n) μ ≤ ν)
    (hhi : ν ≤ b • gaugeMeasureFrom (d := d) (N := towerSize M₀ n) μ) (k : ℕ) :
    a • gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k)) μ
        ≤ towerMeasure M₀ n ν k ∧
      towerMeasure M₀ n ν k
        ≤ b • gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k)) μ := by
  induction k with
  | zero => exact ⟨hlo, hhi⟩
  | succ k ih =>
      rw [towerMeasure_succ]
      have h1 := towerStepDown_mono M₀ (n - k) ih.1
      have h2 := towerStepDown_mono M₀ (n - k) ih.2
      rw [towerStepDown_smul, towerStepDown_gaugeMeasureFrom] at h1 h2
      exact ⟨h1, h2⟩

/-- The crude uniform bound on the Wilson exponent at side `N`:
`|β|·B·#plaquettes`. -/
noncomputable def wilsonExponentBound (d N : ℕ) [NeZero N] (B β : ℝ) : ℝ :=
  |β| * B * (Fintype.card (ConcretePlaquette d N) : ℝ)

omit [MeasurableSpace G] in
theorem abs_neg_beta_mul_wilsonAction_le {N : ℕ} [NeZero N] {pe : G → ℝ}
    {B : ℝ} (hpe : ∀ g, |pe g| ≤ B) (β : ℝ) (A : GaugeConfig d N G) :
    |-β * wilsonAction pe A| ≤ wilsonExponentBound d N B β := by
  have hS : |wilsonAction pe A|
      ≤ B * (Fintype.card (ConcretePlaquette d N) : ℝ) := by
    unfold wilsonAction
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_card_nsmul _ _ B fun p _ => hpe _) ?_
    rw [nsmul_eq_mul, mul_comm]
    exact le_of_eq rfl
  unfold wilsonExponentBound
  calc |-β * wilsonAction pe A| = |β| * |wilsonAction pe A| := by
        rw [abs_mul, abs_neg]
    _ ≤ |β| * (B * (Fintype.card (ConcretePlaquette d N) : ℝ)) :=
        mul_le_mul_of_nonneg_left hS (abs_nonneg β)
    _ = |β| * B * (Fintype.card (ConcretePlaquette d N) : ℝ) := by ring

omit [NeZero d] [MeasurableSpace G] in
theorem wilsonExponentBound_nonneg {N : ℕ} [NeZero N] {pe : G → ℝ}
    {B : ℝ} (hpe : ∀ g, |pe g| ≤ B) (β : ℝ) :
    0 ≤ wilsonExponentBound d N B β := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hpe 1)
  unfold wilsonExponentBound
  positivity

/-- **The Gibbs measure is sandwiched by the product (Haar) measure** with the
explicit (volume-dependent) constants `e^{∓2|β|B·#plaquettes}`. -/
theorem gibbsMeasure_sandwich {N : ℕ} [NeZero N] [MeasurableMul₂ G]
    [MeasurableInv G] (μ : Measure G) [IsProbabilityMeasure μ] {pe : G → ℝ}
    (hpe_meas : Measurable pe) {B : ℝ} (hpe : ∀ g, |pe g| ≤ B) (β : ℝ) :
    ENNReal.ofReal (Real.exp (-(2 * wilsonExponentBound d N B β)))
          • gaugeMeasureFrom (d := d) (N := N) μ
        ≤ gibbsMeasure (d := d) (N := N) μ pe β ∧
      gibbsMeasure (d := d) (N := N) μ pe β
        ≤ ENNReal.ofReal (Real.exp (2 * wilsonExponentBound d N B β))
          • gaugeMeasureFrom (d := d) (N := N) μ :=
  tilted_sandwich (gaugeMeasureFrom (d := d) (N := N) μ)
    ((measurable_wilsonAction hpe_meas).const_mul (-β))
    (abs_neg_beta_mul_wilsonAction_le hpe β)

/-- **Every stage of the concrete RG tower of a Gibbs measure is sandwiched by
the Haar product measure at its own scale**, with the constants of the
starting (finest) lattice. -/
theorem towerMeasure_gibbs_sandwich (M₀ : ℕ) [NeZero M₀] [MeasurableMul₂ G]
    [MeasurableInv G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {pe : G → ℝ} (hpe_meas : Measurable pe) {B : ℝ}
    (hpe : ∀ g, |pe g| ≤ B) (β : ℝ) (n k : ℕ) :
    ENNReal.ofReal (Real.exp (-(2 * wilsonExponentBound d (towerSize M₀ n) B β)))
          • gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k)) μ
        ≤ towerMeasure M₀ n
            (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) k ∧
      towerMeasure M₀ n (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) k
        ≤ ENNReal.ofReal (Real.exp (2 * wilsonExponentBound d (towerSize M₀ n) B β))
          • gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k)) μ :=
  towerMeasure_sandwich M₀ μ n _ _ _
    (gibbsMeasure_sandwich μ hpe_meas hpe β).1
    (gibbsMeasure_sandwich μ hpe_meas hpe β).2 k

/-- **EXISTENCE OF THE EFFECTIVE ACTION AT EVERY SCALE.**  Every stage of the
concrete decimation tower of a Gibbs measure is itself a Gibbs-type measure
over the Haar product measure of its own (coarser) lattice:
`towerMeasure … k = e^{-S_k}·Haar`, for a measurable effective action `S_k`
bounded EVERYWHERE by `2|β|B·#plaquettes(finest lattice)`. -/
theorem exists_effectiveAction_towerMeasure_gibbs (M₀ : ℕ) [NeZero M₀]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {pe : G → ℝ}
    (hpe_meas : Measurable pe) {B : ℝ} (hpe : ∀ g, |pe g| ≤ B) (β : ℝ)
    (n k : ℕ) :
    ∃ S : GaugeConfig d (towerSize M₀ (n - k)) G → ℝ, Measurable S ∧
      (∀ A, |S A| ≤ 2 * wilsonExponentBound d (towerSize M₀ n) B β) ∧
      towerMeasure M₀ n (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) k
        = (gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k)) μ).withDensity
            (fun A => ENNReal.ofReal (Real.exp (-(S A)))) :=
  exists_boundedAction_of_sandwich _ _
    (mul_nonneg (by norm_num) (wilsonExponentBound_nonneg hpe β))
    (towerMeasure_gibbs_sandwich M₀ μ hpe_meas hpe β n k).1
    (towerMeasure_gibbs_sandwich M₀ μ hpe_meas hpe β n k).2

end EffectiveAction

section AbstractPerturbation

variable {α : Type*} [MeasurableSpace α]

/-- Expectation stability under a two-sided sandwich of probability
measures. -/
theorem abs_integral_sub_le_of_sandwich (ν μ : Measure α)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {c : ℝ} (hc0 : 0 ≤ c)
    (hlo : ENNReal.ofReal (Real.exp (-c)) • ν ≤ μ)
    (hhi : μ ≤ ENNReal.ofReal (Real.exp c) • ν) {F : α → ℝ}
    (hF : Measurable F) (hb : ∀ x, |F x| ≤ 1) :
    |(∫ x, F x ∂μ) - ∫ x, F x ∂ν| ≤ 2 * (Real.exp c - 1) := by
  have hbdd : ∀ (m : Measure α) [IsFiniteMeasure m], Integrable F m := by
    intro m _
    refine (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hb x
  have hg0 : ∀ x, 0 ≤ 1 + F x := fun x => by
    have := neg_le_of_abs_le (hb x)
    linarith
  have hg2 : ∀ x, 1 + F x ≤ 2 := fun x => by
    have := le_of_abs_le (hb x)
    linarith
  have hgint : ∀ (m : Measure α) [IsFiniteMeasure m],
      Integrable (fun x => 1 + F x) m := fun m _ =>
    (integrable_const (1 : ℝ)).add (hbdd m)
  have hsplit : ∀ (m : Measure α) [IsProbabilityMeasure m],
      ∫ x, (1 + F x) ∂m = 1 + ∫ x, F x ∂m := by
    intro m _
    rw [integral_add (integrable_const (1 : ℝ)) (hbdd m)]
    simp
  have hgν0 : 0 ≤ ∫ x, (1 + F x) ∂ν := integral_nonneg hg0
  have hgν2 : ∫ x, (1 + F x) ∂ν ≤ 2 := by
    have h := integral_mono (hgint ν) (integrable_const (2 : ℝ)) hg2
    simpa using h
  have hup : ∫ x, (1 + F x) ∂μ ≤ Real.exp c * ∫ x, (1 + F x) ∂ν := by
    have h := integral_mono_measure hhi (ae_of_all _ hg0)
      ((hgint ν).smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul] at h
  have hdn : Real.exp (-c) * ∫ x, (1 + F x) ∂ν ≤ ∫ x, (1 + F x) ∂μ := by
    have h := integral_mono_measure hlo (ae_of_all _ hg0) (hgint μ)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul] at h
  rw [hsplit μ, hsplit ν] at hup hdn
  rw [hsplit ν] at hgν0 hgν2
  have he1 : 1 ≤ Real.exp c := Real.one_le_exp hc0
  have hsum : 2 ≤ Real.exp c + Real.exp (-c) := by
    have h1 := Real.add_one_le_exp c
    have h2 := Real.add_one_le_exp (-c)
    linarith
  have hem : 0 < Real.exp (-c) := Real.exp_pos _
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

end AbstractPerturbation

section HaarCorrelators

variable {d N : ℕ} [NeZero d] [NeZero N] {G : Type*} [Group G] [MeasurableSpace G]

omit [NeZero d] in
/-- Plaquettes at touch-distance at least two have disjoint edge supports. -/
theorem disjoint_plaquetteSupport_of_two_le_dist {p q : ConcretePlaquette d N}
    (hpq : p ≠ q) (hdist : 2 ≤ (touchGraph d N).dist p q) :
    Disjoint (plaquetteSupport p) (plaquetteSupport q) := by
  by_contra hnd
  have hadj : (touchGraph d N).Adj p q := by
    unfold touchGraph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hpq, Or.inl hnd⟩
  have h1 : (touchGraph d N).dist p q = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  omega

/-- **Under the product (Haar) measure, plaquettes with disjoint supports are
exactly uncorrelated** — the truncated two-plaquette correlator vanishes
identically. -/
theorem truncatedPlaquetteCorrelatorOfMeasure_gaugeMeasureFrom_eq_zero
    (μ : Measure G) [IsProbabilityMeasure μ] (f : G → ℝ)
    {p q : ConcretePlaquette d N}
    (hdisj : Disjoint (plaquetteSupport p) (plaquetteSupport q)) :
    truncatedPlaquetteCorrelatorOfMeasure
      (gaugeMeasureFrom (d := d) (N := N) μ) f p q = 0 := by
  have hdep : ∀ r : ConcretePlaquette d N,
      DependsOnPos (fun A : GaugeConfig d N G => ((f (plaquetteHolonomy A r) : ℝ) : ℂ))
        (plaquetteSupport r) := by
    intro r x y hxy
    have hx : configToPos (posToConfig x) = x := gaugeConfigEquiv.left_inv x
    have hy : configToPos (posToConfig y) = y := gaugeConfigEquiv.left_inv y
    have hhol : plaquetteHolonomy (posToConfig x) r = plaquetteHolonomy (posToConfig y) r :=
      plaquetteHolonomy_congr r (fun e he => by rw [hx, hy]; exact hxy e he)
    show ((f (plaquetteHolonomy (posToConfig x) r) : ℝ) : ℂ) = _
    rw [hhol]
  have hK : DependsOnPos (fun A : GaugeConfig d N G => ((f (plaquetteHolonomy A q) : ℝ) : ℂ))
      (plaquetteSupport p)ᶜ := by
    refine (hdep q).mono ?_
    intro e he
    rw [Finset.mem_compl]
    exact fun hmem => (Finset.disjoint_left.mp hdisj) hmem he
  have h := integral_mul_of_disjoint_pos_deps μ (plaquetteSupport p) _ _ (hdep p) hK
  simp only [← Complex.ofReal_mul] at h
  have hreal : ∫ A, f (plaquetteHolonomy A p) * f (plaquetteHolonomy A q)
        ∂(gaugeMeasureFrom (d := d) (N := N) μ)
      = (∫ A, f (plaquetteHolonomy A p) ∂(gaugeMeasureFrom (d := d) (N := N) μ)) *
        ∫ A, f (plaquetteHolonomy A q) ∂(gaugeMeasureFrom (d := d) (N := N) μ) := by
    exact_mod_cast h
  unfold truncatedPlaquetteCorrelatorOfMeasure
  rw [hreal, sub_self]

/-- Truncated-correlator stability under a two-sided sandwich. -/
theorem abs_truncatedCorrelator_sub_le_of_sandwich [MeasurableMul₂ G]
    [MeasurableInv G] (ν μ : Measure (GaugeConfig d N G))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {c : ℝ} (hc0 : 0 ≤ c)
    (hlo : ENNReal.ofReal (Real.exp (-c)) • ν ≤ μ)
    (hhi : μ ≤ ENNReal.ofReal (Real.exp c) • ν) {f : G → ℝ}
    (hfm : Measurable f) (hf : ∀ x, |f x| ≤ 1) (p q : ConcretePlaquette d N) :
    |truncatedPlaquetteCorrelatorOfMeasure μ f p q
        - truncatedPlaquetteCorrelatorOfMeasure ν f p q|
      ≤ 6 * (Real.exp c - 1) := by
  have hmp : ∀ r : ConcretePlaquette d N,
      Measurable (fun A : GaugeConfig d N G => f (plaquetteHolonomy A r)) :=
    fun r => hfm.comp (measurable_plaquetteHolonomy r)
  have hbp : ∀ (r : ConcretePlaquette d N) (A : GaugeConfig d N G),
      |f (plaquetteHolonomy A r)| ≤ 1 := fun r A => hf _
  have hbpq : ∀ A : GaugeConfig d N G,
      |f (plaquetteHolonomy A p) * f (plaquetteHolonomy A q)| ≤ 1 := by
    intro A
    rw [abs_mul]
    exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
  have h1 := abs_integral_sub_le_of_sandwich ν μ hc0 hlo hhi
    ((hmp p).mul (hmp q)) hbpq
  have h2 := abs_integral_sub_le_of_sandwich ν μ hc0 hlo hhi (hmp p) (hbp p)
  have h3 := abs_integral_sub_le_of_sandwich ν μ hc0 hlo hhi (hmp q) (hbp q)
  have hle1 : ∀ (m : Measure (GaugeConfig d N G)) [IsProbabilityMeasure m]
      (r : ConcretePlaquette d N), |∫ A, f (plaquetteHolonomy A r) ∂m| ≤ 1 := by
    intro m _ r
    have h := norm_integral_le_of_norm_le_const (μ := m)
      (f := fun A : GaugeConfig d N G => f (plaquetteHolonomy A r)) (C := 1)
      (ae_of_all _ fun A => by rw [Real.norm_eq_abs]; exact hbp r A)
    simpa using h
  have ha := hle1 μ p
  have hb' := hle1 ν q
  unfold truncatedPlaquetteCorrelatorOfMeasure
  set X := ∫ A, f (plaquetteHolonomy A p) * f (plaquetteHolonomy A q) ∂μ
  set X' := ∫ A, f (plaquetteHolonomy A p) * f (plaquetteHolonomy A q) ∂ν
  set a := ∫ A, f (plaquetteHolonomy A p) ∂μ
  set a' := ∫ A, f (plaquetteHolonomy A p) ∂ν
  set b := ∫ A, f (plaquetteHolonomy A q) ∂μ
  set b' := ∫ A, f (plaquetteHolonomy A q) ∂ν
  have hdecomp : X - a * b - (X' - a' * b')
      = (X - X') - a * (b - b') - b' * (a - a') := by ring
  have hprod1 : |a * (b - b')| ≤ 2 * (Real.exp c - 1) := by
    rw [abs_mul]
    calc |a| * |b - b'| ≤ 1 * |b - b'| :=
          mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ 2 * (Real.exp c - 1) := by rw [one_mul]; exact h3
  have hprod2 : |b' * (a - a')| ≤ 2 * (Real.exp c - 1) := by
    rw [abs_mul]
    calc |b'| * |a - a'| ≤ 1 * |a - a'| :=
          mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
      _ ≤ 2 * (Real.exp c - 1) := by rw [one_mul]; exact h2
  rw [hdecomp]
  have e1 : |(X - X') - a * (b - b') - b' * (a - a')|
      ≤ |(X - X') - a * (b - b')| + |b' * (a - a')| := abs_sub _ _
  have e2 : |(X - X') - a * (b - b')| ≤ |X - X'| + |a * (b - b')| := abs_sub _ _
  linarith

/-- **Ray-correlator smallness near the Haar fixed point** (fixed volume):
a probability measure sandwiched by the product measure with exponent `c`
has all its ray correlators at separation index `t ≥ 1` bounded by
`6(e^c − 1)`. -/
theorem abs_rayCorrelatorOfMeasure_le_of_sandwich [MeasurableMul₂ G]
    [MeasurableInv G] (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (μ : Measure (GaugeConfig d N G)) [IsProbabilityMeasure μ] {c : ℝ}
    (hc0 : 0 ≤ c)
    (hlo : ENNReal.ofReal (Real.exp (-c)) • gaugeMeasureFrom (d := d) (N := N) μ₀ ≤ μ)
    (hhi : μ ≤ ENNReal.ofReal (Real.exp c) • gaugeMeasureFrom (d := d) (N := N) μ₀)
    {f : G → ℝ} (hfm : Measurable f) (hf : ∀ x, |f x| ≤ 1) {t : ℕ}
    (ht : 1 ≤ t) :
    |rayCorrelatorOfMeasure μ f t| ≤ 6 * (Real.exp c - 1) := by
  have hnn : 0 ≤ 6 * (Real.exp c - 1) := by
    have := Real.one_le_exp hc0
    linarith
  unfold rayCorrelatorOfMeasure
  split_ifs with h
  · obtain ⟨hne, hdist⟩ := h.choose_spec
    have hz := truncatedPlaquetteCorrelatorOfMeasure_gaugeMeasureFrom_eq_zero μ₀ f
      (disjoint_plaquetteSupport_of_two_le_dist hne (by omega))
    have hb := abs_truncatedCorrelator_sub_le_of_sandwich
      (gaugeMeasureFrom (d := d) (N := N) μ₀) μ hc0 hlo hhi hfm hf
      h.choose.1 h.choose.2
    rwa [hz, sub_zero] at hb
  · simpa using hnn

end HaarCorrelators

section TowerRemainderBound

variable {d : ℕ} [NeZero d] {G : Type*} [Group G] [MeasurableSpace G]

/-- **Every stage correlator of the concrete tower of a Gibbs measure is
small near the Haar fixed point** (fixed finest volume, separation index
`t ≥ 1`). -/
theorem abs_concreteCovEff_gibbs_le (M₀ : ℕ) [NeZero M₀] [MeasurableMul₂ G]
    [MeasurableInv G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {pe : G → ℝ} (hpe_meas : Measurable pe) {B : ℝ}
    (hpe : ∀ g, |pe g| ≤ B) (β : ℝ) (n : ℕ) {f : G → ℝ} (hfm : Measurable f)
    (hf : ∀ x, |f x| ≤ 1) (k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    |concreteCovEff M₀ n (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) f k t|
      ≤ 6 * (Real.exp (2 * wilsonExponentBound d (towerSize M₀ n) B β) - 1) := by
  haveI : IsProbabilityMeasure (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) :=
    gibbsMeasure_isProbability' μ hpe_meas hpe β
  haveI : IsProbabilityMeasure (towerMeasure M₀ n
      (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) k) :=
    towerMeasure_isProbability M₀ n _ k
  unfold concreteCovEff
  exact abs_rayCorrelatorOfMeasure_le_of_sandwich μ _
    (mul_nonneg (by norm_num) (wilsonExponentBound_nonneg hpe β))
    (towerMeasure_gibbs_sandwich M₀ μ hpe_meas hpe β n k).1
    (towerMeasure_gibbs_sandwich M₀ μ hpe_meas hpe β n k).2 hfm hf ht

/-- **A PROVED BOUND ON THE PRODUCED UV REMAINDER** of the concrete tower of a
Gibbs measure (fixed finest volume; no spatial decay; separation `t ≥ 1`):
`|R_{t,k}| ≤ 12·(e^{2|β|B·#plaquettes} − 1)`. -/
theorem abs_concreteRsc_gibbs_le (M₀ : ℕ) [NeZero M₀] [MeasurableMul₂ G]
    [MeasurableInv G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {pe : G → ℝ} (hpe_meas : Measurable pe) {B : ℝ}
    (hpe : ∀ g, |pe g| ≤ B) (β : ℝ) (n : ℕ) {f : G → ℝ} (hfm : Measurable f)
    (hf : ∀ x, |f x| ≤ 1) (k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    |concreteRsc M₀ n (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) f t k|
      ≤ 12 * (Real.exp (2 * wilsonExponentBound d (towerSize M₀ n) B β) - 1) := by
  have h1 := abs_concreteCovEff_gibbs_le (d := d) M₀ μ hpe_meas hpe β n hfm hf k ht
  have h2 := abs_concreteCovEff_gibbs_le (d := d) M₀ μ hpe_meas hpe β n hfm hf (k + 1) ht
  unfold concreteRsc
  have e1 : |concreteCovEff M₀ n (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) f k t
        - concreteCovEff M₀ n (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) f (k + 1) t|
      ≤ |concreteCovEff M₀ n (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) f k t|
        + |concreteCovEff M₀ n (gibbsMeasure (d := d) (N := towerSize M₀ n) μ pe β) f (k + 1) t| :=
    abs_sub _ _
  linarith

end TowerRemainderBound

section WilsonSUN

variable {d : ℕ} [NeZero d]

/-- `SU(N_c)` is second countable (subspace of a finite-dimensional matrix
space) — the instance that makes multiplication and inversion measurable. -/
local instance instSecondCountableSUN (N_c : ℕ) :
    SecondCountableTopology ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ) := by
  haveI hsc : SecondCountableTopology (Matrix (Fin N_c) (Fin N_c) ℂ) := by
    change SecondCountableTopology (Fin N_c → Fin N_c → ℂ)
    infer_instance
  exact TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val

/-- The Haar probability measure of `SU(N_c)` is left-invariant. -/
local instance instIsMulLeftInvariantSunHaarProb (N_c : ℕ) [NeZero N_c] :
    (sunHaarProb N_c).IsMulLeftInvariant := by
  unfold sunHaarProb
  infer_instance

theorem measurable_fundamentalObservable (N_c : ℕ) [NeZero N_c] :
    Measurable (fundamentalObservable N_c) :=
  (Complex.continuous_re.comp (continuous_trace_sub N_c)).measurable

/-- **THE SU(N) HAAR MEASURE IS AN EXACT FIXED POINT OF THE CONCRETE
DECIMATION**: `(blockMap M)_* (⊗ Haar on the 2M-torus) = ⊗ Haar on the
M-torus`. -/
theorem effectiveMeasure_sunHaar (N_c : ℕ) [NeZero N_c] (M : ℕ) [NeZero M] :
    effectiveMeasure M (gaugeMeasureFrom (d := d) (N := 2 * M) (sunHaarProb N_c))
      = gaugeMeasureFrom (d := d) (N := M) (sunHaarProb N_c) :=
  effectiveMeasure_gaugeMeasureFrom M (sunHaarProb N_c)

/-- The SU(N) Haar product measure is fixed by the whole tower. -/
theorem towerMeasure_sunHaar (N_c : ℕ) [NeZero N_c] (M₀ : ℕ) [NeZero M₀]
    (n k : ℕ) :
    towerMeasure M₀ n
        (gaugeMeasureFrom (d := d) (N := towerSize M₀ n) (sunHaarProb N_c)) k
      = gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k)) (sunHaarProb N_c) :=
  towerMeasure_gaugeMeasureFrom M₀ (sunHaarProb N_c) n k

/-- **Two-sided Haar sandwich of every stage of the Wilson RG tower.** -/
theorem towerMeasure_wilsonGibbs_sandwich (N_c : ℕ) [NeZero N_c] (M₀ : ℕ)
    [NeZero M₀] (β : ℝ) (n k : ℕ) :
    ENNReal.ofReal (Real.exp
          (-(2 * wilsonExponentBound d (towerSize M₀ n) (N_c : ℝ) β)))
          • gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k)) (sunHaarProb N_c)
        ≤ towerMeasure M₀ n
            (wilsonGibbsMeasure (d := d) (N := towerSize M₀ n) N_c β) k ∧
      towerMeasure M₀ n (wilsonGibbsMeasure (d := d) (N := towerSize M₀ n) N_c β) k
        ≤ ENNReal.ofReal (Real.exp
          (2 * wilsonExponentBound d (towerSize M₀ n) (N_c : ℝ) β))
          • gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k)) (sunHaarProb N_c) :=
  towerMeasure_gibbs_sandwich M₀ (sunHaarProb N_c)
    (measurable_fundamentalObservable N_c) (fundamentalObservable_bounded N_c) β n k

/-- **THE EFFECTIVE WILSON ACTION EXISTS AT EVERY SCALE OF THE CONCRETE RG
TOWER.**  For the genuine `SU(N_c)` Wilson Gibbs measure on the torus of side
`2ⁿ·M₀`, the `k`-fold decimated measure is
`e^{-S_k} · (⊗ Haar on the torus of side 2^{n-k}·M₀)` for a measurable
effective action `S_k` with the everywhere bound
`|S_k| ≤ 2·|β|·N_c·#plaquettes(2ⁿ·M₀)`. -/
theorem exists_effectiveAction_towerMeasure_wilsonGibbs (N_c : ℕ) [NeZero N_c]
    (M₀ : ℕ) [NeZero M₀] (β : ℝ) (n k : ℕ) :
    ∃ S : GaugeConfig d (towerSize M₀ (n - k))
          ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ) → ℝ,
      Measurable S ∧
      (∀ A, |S A| ≤ 2 * wilsonExponentBound d (towerSize M₀ n) (N_c : ℝ) β) ∧
      towerMeasure M₀ n (wilsonGibbsMeasure (d := d) (N := towerSize M₀ n) N_c β) k
        = (gaugeMeasureFrom (d := d) (N := towerSize M₀ (n - k))
            (sunHaarProb N_c)).withDensity
            (fun A => ENNReal.ofReal (Real.exp (-(S A)))) :=
  exists_effectiveAction_towerMeasure_gibbs M₀ (sunHaarProb N_c)
    (measurable_fundamentalObservable N_c) (fundamentalObservable_bounded N_c) β n k

/-- **A PROVED (FIXED-VOLUME, NON-DECAYING) BOUND ON THE CONCRETE WILSON UV
REMAINDER.**  For the genuine `SU(N_c)` Wilson Gibbs measure, every produced
remainder `concreteRsc` of the concrete decimation tower at separation index
`t ≥ 1` satisfies
`|R_{t,k}| ≤ 12·(e^{2|β|·N_c·#plaquettes(2ⁿ·M₀)} − 1)`. -/
theorem abs_concreteRsc_wilsonGibbs_le (N_c : ℕ) [NeZero N_c] (M₀ : ℕ)
    [NeZero M₀] (β : ℝ) (n : ℕ)
    {f : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ) → ℝ} (hfm : Measurable f)
    (hf : ∀ x, |f x| ≤ 1) (k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    |concreteRsc M₀ n (wilsonGibbsMeasure (d := d) (N := towerSize M₀ n) N_c β) f t k|
      ≤ 12 * (Real.exp
          (2 * wilsonExponentBound d (towerSize M₀ n) (N_c : ℝ) β) - 1) :=
  abs_concreteRsc_gibbs_le M₀ (sunHaarProb N_c)
    (measurable_fundamentalObservable N_c) (fundamentalObservable_bounded N_c)
    β n hfm hf k ht

/-- **At `β = 0` the concrete Wilson UV remainders vanish identically** (every
scale `k`, every separation index `t ≥ 1`): the infinite-coupling point is an
exact fixed point of the concrete RG, with no produced remainder. -/
theorem concreteRsc_wilsonGibbs_beta_zero (N_c : ℕ) [NeZero N_c] (M₀ : ℕ)
    [NeZero M₀] (n : ℕ)
    {f : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ) → ℝ} (hfm : Measurable f)
    (hf : ∀ x, |f x| ≤ 1) (k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    concreteRsc M₀ n (wilsonGibbsMeasure (d := d) (N := towerSize M₀ n) N_c 0) f t k
      = 0 := by
  have h := abs_concreteRsc_wilsonGibbs_le (d := d) N_c M₀ 0 n hfm hf k ht
  have h0 : wilsonExponentBound d (towerSize M₀ n) (N_c : ℝ) 0 = 0 := by
    unfold wilsonExponentBound
    simp
  rw [h0, mul_zero, Real.exp_zero, sub_self, mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

end WilsonSUN

end YangMills.RG

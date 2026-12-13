import YangMills.RG.BalabanSharp
import YangMills.RG.BalabanBoundary

/-!
# Non-vacuity of the two regions

At every finite coupling there is positive Gibbs probability that
*every* block is bad. Give one direction at each even root the same
nontrivial diagonal value and take an open neighbourhood of these links.
The small-field mass is strictly positive above the explicit threshold.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette GaugeConfig Real MeasureTheory
open scoped Matrix.Norms.Frobenius
variable {L n : ℕ} [NeZero L] [NeZero n] {β δ : ℝ}

theorem gibbs_support {D : Set (Config 4 L n)} (hD : MeasurableSet D)
    {O : Set (Links 4 L n)} (ho : IsOpen O) (hne : O.Nonempty)
    (hs : ∀ x ∈ O, gaugeConfigEquiv x ∈ D) (β : ℝ) : 0 < (gibbs L n β).real D := by
  letI := instSecondCountableSUN n
  letI : (sunHaarProb n).IsOpenPosMeasure := by unfold sunHaarProb; infer_instance
  letI : (productLaw 4 L n).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : PosEdge 4 L => sunHaarProb n)
  let B := gaugeConfigEquiv ⁻¹' D
  have hm : MeasurableSet B := hD.preimage measurable_gaugeConfigEquiv
  let b := β/n
  have hw (x : Links 4 L n) : 0 < W b x := Real.exp_pos _
  have hz : 0 < Z 4 L n b :=
    integral_pos_of_integrable_nonneg_nonzero
      (continuous_const.mul action_cont).rexp (W_int b) (fun x => (hw x).le)
      (hw (fun _ => 1)).ne'
  rw [← integral_indicator_one hD, law_integral, neg_neg]
  refine div_pos ?_ hz
  have he : (fun x => D.indicator (1 : Config 4 L n → ℝ) (gaugeConfigEquiv x) *
      W b x) = B.indicator (W b) := by
    funext x
    by_cases h : gaugeConfigEquiv x ∈ D <;> simp [B,h]
  rw [he, integral_pos_iff_support_of_nonneg
    (Set.indicator_nonneg (fun x _ => (hw x).le)) ((W_int b).indicator hm)]
  refine (ho.measure_pos _ hne).trans_le (measure_mono ?_)
  intro x hx
  exact Function.mem_support.mpr (by rw [Set.indicator_of_mem (show x ∈ B from hs x hx)]
                                     exact (hw x).ne')

def rootFace (y : FinBox 4 L) : ConcretePlaquette 4 (2*L) :=
  ⟨corner y ∅, 0, 1, by decide⟩

def excited (L : ℕ) (U : SU n) : Links 4 (2*L) n :=
  fun e => if e.val.dir = 0 ∧ offset e.val.source = ∅ then U else 1

omit [NeZero n] in
theorem excited_face (U : SU n) (y : FinBox 4 L) :
    plaquetteHolonomy (gaugeConfigEquiv (excited L U)) (rootFace y) = U := by
  rw [rootFace, face_links _ y (by decide : (0 : Fin 4) < 1)
    (Finset.notMem_empty _) (Finset.notMem_empty _)]
  have he (s : Axes) (i : Fin 4) :
      link (gaugeConfigEquiv (excited L U)) y s i =
        if i = 0 ∧ s = ∅ then U else 1 := by
    change (if i = 0 ∧ offset (corner y s) = ∅ then U else 1) = _
    rw [offset_corner]
  simp [he]

theorem far_element (hn : 2 ≤ n) : ∃ U : SU n, 2 ≤ radius U := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨U,_,_,_,hl,_⟩ := spikes (show 0 < m by omega) pi_pos le_rfl
    refine ⟨U,(sq_le_sq₀ (by norm_num) (show 0 ≤ radius U from norm_nonneg _)).mp ?_⟩
    have hc := chord_exact π
    rw [cos_pi] at hc
    have hh := mul_nonneg (factor_pos pi_pos.le le_rfl).le (show 0 ≤ π^2/(m:ℝ) by positivity)
    linarith

/-- Positive probability also for a prescribed simultaneous family of defects. -/
theorem contains_pos (hn : 2 ≤ n) (hd : δ < 2) (B : Finset (FinBox 4 L)) (β : ℝ) :
    0 < (gibbs (2*L) n β).real (contains n δ B) := by
  let O : Set (Links 4 (2*L) n) :=
    ⋂ y : FinBox 4 L, {x | δ < radius (plaquetteHolonomy (gaugeConfigEquiv x) (rootFace y))}
  have ho : IsOpen O := by
    refine isOpen_iInter_of_finite fun y => isOpen_lt continuous_const (radius_cont.comp ?_)
    simp only [links_hol]
    fun_prop
  obtain ⟨U,hu⟩ := far_element hn
  have hne : O.Nonempty := ⟨excited L U, Set.mem_iInter.mpr fun y => by
    exact lt_of_lt_of_eq (hd.trans_le hu) (congrArg radius (excited_face U y)).symm⟩
  refine gibbs_support (measurable_contains B) ho hne ?_ β
  intro x hx y _
  apply (mem_blocks _ _).mpr
  intro h
  exact (not_lt.mpr (h (rootFace y) (base_corner _ _))) (Set.mem_iInter.mp hx y)

theorem penalty_lt_one {m : ℕ} (hm : 0 < m) (hb : 0 < β) (hd : 0 < δ) :
    penalty n m β δ < 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [penalty, Real.exp_lt_one_iff, neg_mul, neg_mul, neg_div, neg_lt_zero]
  positivity

theorem nontrivial_split (hn : 2 ≤ n) (hd : 0 < δ) (hd' : δ < 2)
    (hb : 0 < β) (ht : threshold (2*L) n 1 δ ≤ β) :
    0 < (gibbs (2*L) n β).real (region (2*L) n δ) ∧
    0 < (gibbs (2*L) n β).real (region (2*L) n δ)ᶜ ∧
    (gibbs (2*L) n β).real (region (2*L) n δ)ᶜ ≤ penalty n 1 β δ ∧
    penalty n 1 β δ < 1 := by
  have hp := penalty_lt_one (n:=n) one_pos hb hd
  refine ⟨(sub_pos.mpr hp).trans_le (region_mass hd hb.le ht),?_,
    peierls_complement hd hb.le ht,hp⟩
  refine (contains_pos hn hd' ({0} : Finset (FinBox 4 L)) β).trans_le
    (measureReal_mono ?_)
  rw [← sector_empty]
  intro A h
  have he : (0 : FinBox 4 L) ∈ blocks A δ := h (Finset.mem_singleton_self _)
  exact fun ha => (Finset.not_nonempty_empty (α:=FinBox 4 L))
    ((show blocks A δ = ∅ from ha) ▸ (show (blocks A δ).Nonempty from ⟨_,he⟩))

end YangMills.RG.Balaban

import YangMills.RG.BalabanWeight
import YangMills.RG.BlockMapMonotonicity

/-! The four-dimensional Wilson law in positive-edge coordinates.
The normalized coupling β corresponds to the bare parameter -(β/n). -/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset

theorem card_plane : Fintype.card (BlockMono.Plane 4) = 6 := by decide

theorem card_sites (N : ℕ) : Fintype.card (FinBox 4 N) = N ^ 4 := by
  simp [FinBox]

theorem card_plaquettes (N : ℕ) : Fintype.card (ConcretePlaquette 4 N) = 6 * N ^ 4 := by
  rw [Fintype.card_congr (BlockMono.plaqEquiv N), Fintype.card_prod, card_plane,
    card_sites, mul_comm]

def edgeEquiv (N : ℕ) : PosEdge 4 N ≃ FinBox 4 N × Fin 4 where
  toFun e := (e.val.source, e.val.dir)
  invFun x := ⟨⟨x.1, x.2, true⟩, rfl⟩
  left_inv := by rintro ⟨⟨x, i, b⟩, h⟩; change b = true at h; subst b; rfl
  right_inv _ := rfl

theorem card_posEdges (N : ℕ) : Fintype.card (PosEdge 4 N) = 4 * N ^ 4 := by
  rw [Fintype.card_congr (edgeEquiv N), Fintype.card_prod, Fintype.card_fin,
    card_sites, mul_comm]

variable {L n : ℕ} [NeZero L] [NeZero n]

def edgeShift (v : FinBox 4 L) : Equiv.Perm (PosEdge 4 L) :=
  (edgeEquiv L).trans ((Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)).trans
    (edgeEquiv L).symm)

def linkShift (n : ℕ) (v : FinBox 4 L) : Links 4 L n ≃ᵐ Links 4 L n :=
  (MeasurableEquiv.piCongrLeft (fun _ => SU n) (edgeShift v)).symm

theorem productLaw_shift (v : FinBox 4 L) :
    MeasurePreserving (linkShift n v) (productLaw 4 L n) (productLaw 4 L n) :=
  MeasurePreserving.symm _ (measurePreserving_piCongrLeft
    (fun _ : PosEdge 4 L => sunHaarProb n) (edgeShift v))

omit [NeZero n] in
theorem config_linkShift (v : FinBox 4 L) (x : Links 4 L n) :
    gaugeConfigEquiv (linkShift n v x) = BlockMono.shiftConfig v (gaugeConfigEquiv x) := by
  apply gaugeConfigEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  funext e
  rcases e with ⟨⟨s, i, b⟩, h⟩
  change b = true at h
  subst b
  rfl

omit [NeZero n] in
theorem wilsonAction_shift (v : FinBox 4 L) (A : Config 4 L n) (c : SU n → ℝ) :
    wilsonAction c (BlockMono.shiftConfig v A) = wilsonAction c A := by
  rw [BlockMono.wilsonAction_eq_sum, BlockMono.wilsonAction_eq_sum]
  refine sum_congr rfl fun π _ => ?_
  simp_rw [BlockMono.plaquetteHolonomy_shiftConfig]
  exact Equiv.sum_comp (Equiv.addRight v) (fun s =>
    c (plaquetteHolonomy A ⟨s, π.1.1, π.1.2, π.2⟩))

/-- Lemma 2a. Reindex the product Haar measure and the plaquette sum
by the same translation. The coupling can have either sign. -/
theorem translationInvariant_gibbs (L n : ℕ) [NeZero L] [NeZero n] (β : ℝ) :
    BlockMono.TranslationInvariant (gibbs L n β) := by
  intro v
  have hd (A : Config 4 L n) : density β (BlockMono.shiftConfig v A) = density β A :=
    congrArg (fun r : ℝ => Real.exp (-β * r)) (wilsonAction_shift v A defect)
  ext D hD
  rw [Measure.map_apply (BlockMono.measurable_shiftConfig v) hD]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (gibbs L n β).real _ = (gibbs L n β).real _
  rw [← integral_indicator_one (hD.preimage (BlockMono.measurable_shiftConfig v)),
    ← integral_indicator_one hD, gibbs_integral, gibbs_integral]
  congr 1
  rw [← (productLaw_shift (n := n) v).integral_comp'
    (fun x => D.indicator 1 (gaugeConfigEquiv x) * density β (gaugeConfigEquiv x))]
  apply integral_congr_ae
  filter_upwards with x
  rw [config_linkShift, hd]
  by_cases hx : BlockMono.shiftConfig v (gaugeConfigEquiv x) ∈ D
  · rw [Set.indicator_of_mem (show gaugeConfigEquiv x ∈ BlockMono.shiftConfig v ⁻¹' D from hx),
      Set.indicator_of_mem hx]; rfl
  · rw [Set.indicator_of_notMem (show gaugeConfigEquiv x ∉ BlockMono.shiftConfig v ⁻¹' D from hx),
      Set.indicator_of_notMem hx]

omit [NeZero n] in
/-- Pull a continuous observable back to the compact space of positive links. -/
theorem measurable_of_links {F : Config 4 L n → ℝ}
    (h : Continuous (fun x : Links 4 L n => F (gaugeConfigEquiv x))) : Measurable F := by
  letI := instSecondCountableSUN n
  have hc := h.measurable.comp (gaugeConfigMEquiv (d := 4) (N := L) (G := SU n)).symm.measurable
  simpa only [Function.comp_def, show ∀ A : Config 4 L n,
    gaugeConfigEquiv (gaugeConfigMEquiv.symm A) = A from gaugeConfigEquiv.apply_symm_apply] using hc

theorem integrable_of_links {F : Config 4 L n → ℝ}
    (h : Continuous (fun x : Links 4 L n => F (gaugeConfigEquiv x)))
    (μ : Measure (Config 4 L n)) [IsFiniteMeasure μ] : Integrable F μ := by
  letI := instSecondCountableSUN n
  have hi := h.integrable_of_hasCompactSupport
    (μ := μ.map gaugeConfigMEquiv.symm) (HasCompactSupport.of_compactSpace _)
  have hc := hi.comp_measurable gaugeConfigMEquiv.symm.measurable
  simpa only [Function.comp_def, show ∀ A : Config 4 L n,
    gaugeConfigEquiv (gaugeConfigMEquiv.symm A) = A from gaugeConfigEquiv.apply_symm_apply] using hc

end YangMills.RG.BalabanCubeBridge

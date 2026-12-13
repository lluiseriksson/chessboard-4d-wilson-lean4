import YangMills.RG.BalabanDeficit

/-! Translation invariance accounts for the multiplicity 16 in dimension four.
Strictness for Wilson laws uses a single positive point and full support. -/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset

variable {L n : ℕ} [NeZero L] [NeZero n]

theorem continuous_totalWilsonCost :
    Continuous (fun x : Links 4 L n => BlockMono.totalWilsonCost n (gaugeConfigEquiv x)) :=
  continuous_finset_sum (univ : Finset (ConcretePlaquette 4 L)) fun p _ => continuous_face p

private theorem mean_face (μ : Measure (Config 4 L n)) (hμ : BlockMono.TranslationInvariant μ)
    (s : FinBox 4 L) (i j : Fin 4) (h : i < j) :
    ∫ A, defect (plaquetteHolonomy A ⟨s,i,j,h⟩) ∂μ =
      ∫ A, defect (plaquetteHolonomy A ⟨0,i,j,h⟩) ∂μ := by
  have he := integral_map (μ := μ) (BlockMono.measurable_shiftConfig s).aemeasurable
    (f := fun A => defect (plaquetteHolonomy A ⟨0,i,j,h⟩))
    (measurable_of_links (continuous_face _)).aestronglyMeasurable
  rw [hμ s] at he
  simp only [ BlockMono.plaquetteHolonomy_shiftConfig, zero_add] at he
  exact he.symm

private theorem mean_tile (μ : Measure (Config 4 (2 * L) n)) [IsProbabilityMeasure μ]
    (hμ : BlockMono.TranslationInvariant μ) (p : ConcretePlaquette 4 L) :
    ∫ A, (defect (plaquetteHolonomy (blockMap L A) p) + blockDeficit A p) ∂μ =
      16 * ∫ A, defect (plaquetteHolonomy A ⟨0,p.dir1,p.dir2,p.hlt⟩) ∂μ := by
  have hi (q : ConcretePlaquette 4 (2*L)) :
      Integrable (fun A => defect (plaquetteHolonomy A q)) μ :=
    integrable_of_links (continuous_face q) μ
  simp only [blockDeficit, add_sub_cancel]
  rw [integral_const_mul, integral_add (((hi _).add'' (hi _)).add'' (hi _)) (hi _),
    integral_add ((hi _).add'' (hi _)) (hi _), integral_add (hi _) (hi _)]
  simp only [BlockMono.fineP00, BlockMono.fineP10, BlockMono.fineP01, BlockMono.fineP11,
    BlockMono.plaqAt, mean_face μ hμ]
  ring

/-- Lemma 2b. The equality uses translation invariance only on the fine torus. -/
theorem effectiveMeasure_cost_deficit_eq
    (μ : Measure (Config 4 (2 * L) n)) [IsProbabilityMeasure μ]
    (hμ : BlockMono.TranslationInvariant μ) :
    ∫ V, BlockMono.totalWilsonCost n V ∂(effectiveMeasure L μ)
      = (∫ A, BlockMono.totalWilsonCost n A ∂μ)
        - ∫ A, (∑ p : ConcretePlaquette 4 L, blockDeficit A p) ∂μ := by
  have hi (p : ConcretePlaquette 4 L) :
      Integrable (fun A => defect (plaquetteHolonomy (blockMap L A) p)) μ :=
    (integrable_of_links (F := fun V => defect (plaquetteHolonomy V p)) (continuous_face p) (effectiveMeasure L μ)).comp_measurable
      (measurable_blockMap L)
  have hd (p : ConcretePlaquette 4 L) :
      Integrable (fun A => blockDeficit A p) μ :=
    integrable_of_links (continuous_blockDeficit p) μ
  rw [eq_sub_iff_add_eq, effectiveMeasure, integral_map (measurable_blockMap L).aemeasurable
    (measurable_of_links (F := BlockMono.totalWilsonCost n) continuous_totalWilsonCost).aestronglyMeasurable]
  change (∫ A, ∑ p : ConcretePlaquette 4 L, defect (plaquetteHolonomy (blockMap L A) p) ∂μ) +
    _ = ∫ A, ∑ q : ConcretePlaquette 4 (2*L), defect (plaquetteHolonomy A q) ∂μ
  rw [integral_finset_sum _ (fun p _ => hi p), integral_finset_sum _ (fun p _ => hd p),
    integral_finset_sum _ (f := fun (q : ConcretePlaquette 4 (2*L)) A => defect (plaquetteHolonomy A q))
      (fun q _ => integrable_of_links (continuous_face q) μ), ← sum_add_distrib]
  simp_rw [← integral_add (hi _) (hd _), mean_tile μ hμ]
  rw [BlockMono.sum_plaquette, BlockMono.sum_plaquette
    (fun q : ConcretePlaquette 4 (2*L) => ∫ A, defect (plaquetteHolonomy A q) ∂μ)]
  refine sum_congr rfl fun π _ => ?_
  let k := ∫ A, defect (plaquetteHolonomy A ⟨0,π.1.1,π.1.2,π.2⟩) ∂μ
  change (∑ _x : FinBox 4 L, 16 * k) = _
  simp only [mean_face μ hμ, sum_const, card_univ, card_sites, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem excited_blockDeficit_lower (hn : 2 ≤ n) :
    ∃ U : SU n, 16 / (n : ℝ) ≤ blockDeficit (gaugeConfigEquiv (excited L U))
      (⟨0, 0, 1, by decide⟩ : ConcretePlaquette 4 L) := by
  obtain ⟨U,hu⟩ := far_element hn
  refine ⟨U, ?_⟩
  rw [excited_blockDeficit, defect_eq]
  have hp : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  field_simp
  nlinarith

/-- Lemma 2c. A single excitation makes the sum strictly positive on
an open set of positive Gibbs mass. This works also for L = 1. -/
theorem effectiveMeasure_cost_strict_drop
    (hn : 2 ≤ n) (β : ℝ) :
    ∫ V, BlockMono.totalWilsonCost n V ∂(effectiveMeasure L (gibbs (2 * L) n β))
      < ∫ A, BlockMono.totalWilsonCost n A ∂(gibbs (2 * L) n β) := by
  rw [effectiveMeasure_cost_deficit_eq _ (translationInvariant_gibbs _ _ _), sub_lt_self_iff]
  let F (A : Config 4 (2 * L) n) := ∑ p : ConcretePlaquette 4 L, blockDeficit A p
  have hc : Continuous (fun x : Links 4 (2 * L) n => F (gaugeConfigEquiv x)) :=
    continuous_finset_sum _ fun p _ => continuous_blockDeficit p
  have hf : 0 ≤ F := fun A => sum_nonneg fun p _ => blockDeficit_nonneg A p
  have hm := measurableSet_support (measurable_of_links (F := F) hc)
  rw [integral_pos_iff_support_of_nonneg hf (integrable_of_links hc _)]
  refine (ENNReal.toReal_pos_iff.mp (gibbs_support hm
    (isOpen_lt (continuous_const (y := (0 : ℝ))) hc) ?_ (fun x hx => Function.mem_support.mpr (ne_of_gt hx)) β)).1
  obtain ⟨U,hu⟩ := excited_blockDeficit_lower (L := L) hn
  refine ⟨excited L U, ?_⟩
  exact lt_of_lt_of_le (by positivity : 0 < 16 / (n : ℝ))
    (hu.trans (single_le_sum (f := fun p => blockDeficit (gaugeConfigEquiv (excited L U)) p)
      (fun p _ => blockDeficit_nonneg _ p) (mem_univ _)))

end YangMills.RG.BalabanCubeBridge

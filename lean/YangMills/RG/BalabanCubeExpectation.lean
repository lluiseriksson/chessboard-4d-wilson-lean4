import YangMills.RG.BalabanCostDrop
import YangMills.RG.BalabanCubeBounds
import YangMills.RG.BalabanBlockCount

/-! Expectations for the actual one-step pushforward. Only the last
corollary rewrites the coarse cost by translation invariance. -/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset

theorem continuous_totalEqCost {N n : ℕ} [NeZero N] [NeZero n] :
    Continuous (fun x : Links 4 N n => totalEqCost n (gaugeConfigEquiv x)) := by
  have he (x : Links 4 N n) (y : FinBox 4 N) (i : Fin 4) :
      lk (gaugeConfigEquiv x) y i = BlockMono.suToU n (x ⟨⟨y,i,true⟩,rfl⟩) := rfl
  refine continuous_finset_sum _ fun Q _ => ?_
  simp only [cubeEqCost, Sun.Cube.Sh, latticeCube, he, ← map_inv, ← map_mul, add_div,
    action_normalized, defect_eq_plaquetteCost]
  have hc := BlockMono.continuous_plaquetteCost n
  fun_prop

/-- Integrating the pointwise estimate only requires an estimate for the mean
bad-block count. In particular no invariance assumption is required here. -/
theorem effectiveMeasure_cubeShadow_of_count {L n : ℕ} [NeZero L] [NeZero n] (hn : 2 ≤ n)
    {δ K : ℝ} (hd : 0 ≤ δ) (μ : Measure (Config 4 (2 * L) n)) [IsProbabilityMeasure μ]
    (hk : ∫ A, ((blocks A δ).card : ℝ) ∂μ ≤ K) :
    ∫ V, (totalEqCost n V - 8 * BlockMono.totalWilsonCost n V) ∂(effectiveMeasure L μ)
      ≤ (32 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ *
          (∫ V, BlockMono.totalWilsonCost n V ∂(effectiveMeasure L μ))
        + 16 * cubeExcessCeiling n * K := by
  let F (V : Config 4 L n) := totalEqCost n V - 8 * BlockMono.totalWilsonCost n V
  let t := (32 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ
  let C := 16 * cubeExcessCeiling n
  have hc : Continuous (fun x : Links 4 L n => F (gaugeConfigEquiv x)) :=
    continuous_totalEqCost.sub (continuous_const.mul continuous_totalWilsonCost)
  have hf := integrable_of_links (F := F) hc (effectiveMeasure L μ)
  have hw := integrable_of_links (F := BlockMono.totalWilsonCost n)
    continuous_totalWilsonCost (effectiveMeasure L μ)
  have hi := hf.comp_measurable (measurable_blockMap L)
  have ht := (hw.comp_measurable (measurable_blockMap L)).const_mul t
  have hb := (integrable_blockCount (δ := δ) μ).const_mul C
  have h := integral_mono hi (ht.add'' hb) (fun A => blockMap_cubeShadow_pointwise hn hd A)
  rw [integral_add ht hb, integral_const_mul, integral_const_mul] at h
  change (∫ V, F V ∂(effectiveMeasure L μ)) ≤
    t * (∫ V, BlockMono.totalWilsonCost n V ∂(effectiveMeasure L μ)) + C * K
  rw [effectiveMeasure, integral_map (measurable_blockMap L).aemeasurable hf.aestronglyMeasurable,
    integral_map (measurable_blockMap L).aemeasurable hw.aestronglyMeasurable]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk
    (mul_nonneg (by norm_num) (cubeExcessCeiling_nonneg n))))

/-- Lemma 4.2, primary form: no translation invariance used. -/
theorem effectiveMeasure_cubeShadow_bound {L n : ℕ} [NeZero L] [NeZero n]
    (hn : 2 ≤ n) {β δ : ℝ} (hd : 0 < δ) (hb : 0 < β)
    (ht : threshold (2 * L) n 1 δ ≤ β) :
    ∫ V, (totalEqCost n V - 8 * BlockMono.totalWilsonCost n V)
        ∂(effectiveMeasure L (gibbs (2 * L) n β))
      ≤ (32 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ
          * ∫ V, BlockMono.totalWilsonCost n V ∂(effectiveMeasure L (gibbs (2 * L) n β))
        + 16 * cubeExcessCeiling n * (penalty n 1 β δ / (1 - penalty n 1 β δ)) := by
  exact effectiveMeasure_cubeShadow_of_count hn hd.le _ (expected_blocks_le hd hb ht)

/-- Lemma 4.2, Stage-1 form: rewrite the coarse cost by Lemma 2a + 2b. -/
theorem effectiveMeasure_cubeShadow_bound' {L n : ℕ} [NeZero L] [NeZero n]
    (hn : 2 ≤ n) {β δ : ℝ} (hd : 0 < δ) (hb : 0 < β)
    (ht : threshold (2 * L) n 1 δ ≤ β) :
    ∫ V, (totalEqCost n V - 8 * BlockMono.totalWilsonCost n V)
        ∂(effectiveMeasure L (gibbs (2 * L) n β))
      ≤ (32 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ
          * ((∫ A, BlockMono.totalWilsonCost n A ∂(gibbs (2 * L) n β))
              - ∫ A, (∑ p : ConcretePlaquette 4 L, blockDeficit A p) ∂(gibbs (2 * L) n β))
        + 16 * cubeExcessCeiling n * (penalty n 1 β δ / (1 - penalty n 1 β δ)) := by
  rw [← effectiveMeasure_cost_deficit_eq _ (translationInvariant_gibbs _ _ _)]
  exact effectiveMeasure_cubeShadow_bound hn hd hb ht

end YangMills.RG.BalabanCubeBridge

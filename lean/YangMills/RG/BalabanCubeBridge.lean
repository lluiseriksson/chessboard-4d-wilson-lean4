import YangMills.RG.BalabanCubeExpectation
import YangMills.RG.BalabanChessboard

/-! # One-step Wilson block and cube bounds in four dimensions

The unconditional estimates use the volume-dependent one-defect threshold.
At a fixed volume a single-plane chessboard hypothesis gives a bound per
coarse block with a volume-independent threshold. Its input law is the
fine Wilson law at bare parameter -(β/n). No action for the pushforward
or iteration of the Peierls estimate is assumed. -/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset

variable {L n : ℕ} [NeZero L] [NeZero n]

/-- Lemma 5.3 in intensive form. The chessboard input concerns only side 2L. -/
theorem intensive_cubeShadow_of_chessboard (hn : 2 ≤ n) {δ β : ℝ}
    (hd : 0 < δ) (hb : 0 ≤ β) (hβ : uniformThreshold n δ ≤ β)
    (hchess : SinglePlaneChessboard (2 * L) n β δ) :
    (∫ V, (totalEqCost n V - 8 * BlockMono.totalWilsonCost n V)
        ∂(effectiveMeasure L (gibbs (2 * L) n β))) / (L : ℝ)^4
      ≤ (32 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ *
          ((∫ V, BlockMono.totalWilsonCost n V ∂(effectiveMeasure L (gibbs (2 * L) n β))) /
            (L : ℝ)^4) + 16 * cubeExcessCeiling n * Real.exp (-β * δ^2 / (96*n)) := by
  have h := effectiveMeasure_cubeShadow_of_count hn hd.le _
    (expected_blocks_le_of_chessboard hd hb hβ hchess)
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [div_le_iff₀ (by positivity), add_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ (by positivity)]
  exact h.trans_eq (by ring)

/-- Translations pass through the existing tower even though the law at
later stages has no Wilson density supplied by these results. -/
theorem tower_translationInvariant_gibbs (L n : ℕ) [NeZero L] [NeZero n] (m k : ℕ) (β : ℝ) :
    BlockMono.TranslationInvariant (towerMeasure L m (gibbs (towerSize L m) n β) k) :=
  BlockMono.towerMeasure_translationInvariant L m _ (translationInvariant_gibbs _ _ _) k

theorem su3_constants (β : ℝ) :
    Sun.beta 3 = 1 / 2 ∧ cubeExcessCeiling 3 = 3 / 2 ∧
    (8/3) * Real.sqrt (Sun.beta 3) * (1/12) = Real.sqrt 2 / 9 ∧
    penalty 3 1 β (1/12) = Real.exp (-β/3456) := by
  have he : Sun.beta 3 = 1 / 2 := by norm_num [Sun.beta]
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [cubeExcessCeiling, if_neg (by decide : ¬ Even 3)]
    norm_num [Real.cos_pi_div_three]
  · have hs : Real.sqrt (1/2) = Real.sqrt 2 / 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 / 2),
        div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rw [he, hs]
    ring
  · unfold penalty
    congr 1
    push_cast
    ring

/-- At δ = 1/12 the SU(3) small-field charts are unique on all internal links. -/
theorem su3_internal_chart (A : Config 4 (2*L) 3) (y : FinBox 4 L) (hg : Good A (1/12) y)
    (s : Axes) (i : Fin 4) (hi : i ∉ s) :
    radius (link (fixed A) y s i) ≤ 1/4 ∧ ∃! H, Chart (link (fixed A) y s i) H := by
  have hr := axial_bound A y (by norm_num) hg.small s i hi
  norm_num at hr
  exact ⟨hr, unique_chart hr (by norm_num) (by norm_num)⟩

/-- Above the one-defect threshold both sectors have strictly positive
mass, and the equatorial error has the explicit SU(3) coefficient. -/
theorem su3_cubeShadow {β : ℝ} (hβ : max 1 (threshold (2*L) 3 1 (1/12)) ≤ β) :
    0 < (gibbs (2*L) 3 β).real (region (2*L) 3 (1/12)) ∧
    0 < (gibbs (2*L) 3 β).real (region (2*L) 3 (1/12))ᶜ ∧
    ∫ V, (totalEqCost 3 V - 8 * BlockMono.totalWilsonCost 3 V)
        ∂(effectiveMeasure L (gibbs (2*L) 3 β))
      ≤ (4 * Real.sqrt 2 / 9) * (∫ V, BlockMono.totalWilsonCost 3 V
          ∂(effectiveMeasure L (gibbs (2*L) 3 β))) +
        24 * Real.exp (-β / 3456) / (1 - Real.exp (-β / 3456)) := by
  obtain ⟨h1,ht⟩ := max_le_iff.mp hβ
  have hb : 0 < β := lt_of_lt_of_le zero_lt_one h1
  obtain ⟨hp,hq,_⟩ := nontrivial_split (by decide) (by norm_num) (by norm_num) hb ht
  refine ⟨hp,hq,?_⟩
  have h := effectiveMeasure_cubeShadow_bound (by decide) (by norm_num) hb ht
  obtain ⟨_,hc,hs,he⟩ := su3_constants β
  have ht' : (32/3) * Real.sqrt (Sun.beta 3) * (1/12) = 4 * Real.sqrt 2 / 9 := by
    linarith only [hs]
  rw [hc,he, Nat.cast_ofNat,ht'] at h
  exact h.trans_eq (by ring)

end YangMills.RG.BalabanCubeBridge

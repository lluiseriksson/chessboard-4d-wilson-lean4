import YangMills.RG.BalabanWitness

/-!
# One-step weak-coupling split on the Wilson pushforward

The large-block penalty holds simultaneously for all specified families
above the one-defect threshold. Conditioning on the small-field region
before blocking changes any coarse event probability by at most the
one-defect penalty.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette GaugeConfig MeasureTheory ProbabilityTheory
variable {L n m : ℕ} [NeZero L] [NeZero n] {β δ : ℝ}

omit [NeZero L] [NeZero n] in
theorem threshold_le_one (L n : ℕ) (hm : 0 < m) (hd : 0 < δ) :
    threshold L n m δ ≤ threshold L n 1 δ := by
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 ≤ faces L := Nat.cast_nonneg _
  have he : 0 ≤ bonds L := Nat.cast_nonneg _
  have hr := (comparison_budget L one_pos hd).1
  have hρ : comparisonRadius L 1 δ ≤ comparisonRadius L m δ := by
    unfold comparisonRadius
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by simpa using hh) (sq_nonneg _)) (by positivity)
  have hk : mesh n (comparisonRadius L m δ) ≤ mesh n (comparisonRadius L 1 δ) :=
    Nat.add_le_add_right (Nat.floor_mono
      (div_le_div_of_nonneg_left (by positivity) hr hρ)) _
  have hlog (r : ℝ) : 0 ≤ Real.log (2 * (mesh n r : ℝ) + 1) :=
    Real.log_nonneg (by simp)
  have hden : 0 < ((1:ℕ):ℝ)*δ^2 := by positivity
  unfold threshold entropy
  apply div_le_div₀
  · exact mul_nonneg (by positivity) (mul_nonneg he (mul_nonneg (by positivity) (hlog _)))
  · gcongr
  · exact hden
  · gcongr
    exact hm

/-- The probability lies strictly between zero and one for each such family. -/
theorem simultaneous (hn : 2 ≤ n) (hd : 0 < δ) (hd' : δ < 2)
    (hb : 0 < β) (ht : threshold (2*L) n 1 δ ≤ β)
    (B : Finset (FinBox 4 L)) (hne : B.Nonempty) :
    0 < (gibbs (2*L) n β).real (contains n δ B) ∧
    (gibbs (2*L) n β).real (contains n δ B) ≤ penalty n B.card β δ ∧
    penalty n B.card β δ < 1 :=
  ⟨contains_pos hn hd' B β,peierls_blocks B hne hd hb.le
    ((threshold_le_one _ _ hne.card_pos hd).trans ht),penalty_lt_one hne.card_pos hb hd⟩

theorem effective_split (β δ : ℝ) {D : Set (Config 4 L n)} (hD : MeasurableSet D) :
    (effectiveMeasure L (gibbs (2*L) n β)).real D =
      ∑ B : Finset (FinBox 4 L), (gibbs (2*L) n β).real
        ({A | blockMap L (fixed A) ∈ D} ∩ sector n δ B) := by
  simp_rw [block_fixed]
  rw [effectiveMeasure, Measure.real, Measure.map_apply (measurable_blockMap L) hD]
  exact split_law β δ (hD.preimage (measurable_blockMap L))

theorem conditional_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} (hs : MeasurableSet S) (hp : 0 < μ.real S)
    (T : Set Ω) : |μ.real T - (cond μ S).real T| ≤ μ.real Sᶜ := by
  have hh : (cond μ S).real T = μ.real (T ∩ S) / μ.real S := by
    simp only [Measure.real, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Set.inter_comm S T, div_eq_inv_mul]
  let q := μ.real (T ∩ S) / μ.real S
  have hq : 0 ≤ q := div_nonneg measureReal_nonneg hp.le
  have hq' : q ≤ 1 := (div_le_one hp).mpr (measureReal_mono Set.inter_subset_right)
  have hT : μ.real T = q * μ.real S + μ.real (T \ S) := by
    rw [show q * μ.real S = μ.real (T ∩ S) from div_mul_cancel₀ _ hp.ne',
      measureReal_inter_add_diff hs]
  have h1 : μ.real (T \ S) ≤ μ.real Sᶜ := measureReal_mono (fun _ hx => hx.2)
  have h0 : 0 ≤ μ.real (T \ S) := measureReal_nonneg
  have he : μ.real T - q = μ.real (T \ S) - q * μ.real Sᶜ := by
    rw [hT, probReal_compl_eq_one_sub hs]
    ring
  rw [hh, he, abs_le]
  exact ⟨by linarith [mul_le_of_le_one_left (show 0 ≤ μ.real Sᶜ from measureReal_nonneg) hq'],
    by linarith [mul_nonneg hq (show 0 ≤ μ.real Sᶜ from measureReal_nonneg)]⟩

/-- Normalized small-field pushforward versus the actual effective law.
The estimate is uniform over measurable coarse events. -/
theorem effective_error (hd : 0 < δ) (hb : 0 < β) (ht : threshold (2*L) n 1 δ ≤ β)
    {D : Set (Config 4 L n)} (hD : MeasurableSet D) :
    |(effectiveMeasure L (gibbs (2*L) n β)).real D -
      (effectiveMeasure L (cond (gibbs (2*L) n β) (region (2*L) n δ))).real D| ≤
      penalty n 1 β δ := by
  have hp := (sub_pos.mpr (penalty_lt_one (n:=n) one_pos hb hd)).trans_le
    (region_mass hd hb.le ht)
  rw [effectiveMeasure, effectiveMeasure, Measure.real, Measure.real,
    Measure.map_apply (measurable_blockMap L) hD, Measure.map_apply (measurable_blockMap L) hD]
  exact (conditional_error _ measurable_region hp _).trans (peierls_complement hd hb.le ht)

end YangMills.RG.Balaban

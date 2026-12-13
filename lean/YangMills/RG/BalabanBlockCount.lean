import YangMills.RG.BalabanTranslation

/-! Two finite decompositions of the expected number of bad blocks. -/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset

variable {L n : ℕ} [NeZero L] [NeZero n] {δ β : ℝ}

omit [NeZero n] in
theorem blockCount_eq (A : Config 4 (2 * L) n) (δ : ℝ) :
    ((blocks A δ).card : ℝ) =
      ∑ y : FinBox 4 L, (contains n δ {y}).indicator 1 A := by
  classical
  simp [contains, Set.indicator]

theorem integrable_blockCount (μ : Measure (Config 4 (2 * L) n)) [IsFiniteMeasure μ] :
    Integrable (fun A => ((blocks A δ).card : ℝ)) μ := by
  simp_rw [blockCount_eq]
  exact integrable_finset_sum _ fun y _ =>
    (integrable_const (1 : ℝ)).indicator (measurable_contains {y})

theorem integral_blockCount (μ : Measure (Config 4 (2 * L) n)) [IsFiniteMeasure μ] :
    ∫ A, ((blocks A δ).card : ℝ) ∂μ =
      ∑ y : FinBox 4 L, μ.real (contains n δ {y}) := by
  simp_rw [blockCount_eq]
  rw [integral_finset_sum _ (f := fun y : FinBox 4 L => (contains n δ {y}).indicator 1)
    (fun y _ => (integrable_const (1 : ℝ)).indicator (measurable_contains {y}))]
  exact sum_congr rfl fun y _ => integral_indicator_one (measurable_contains {y})

theorem measurable_blockCount_ge (m : ℕ) :
    MeasurableSet {A : Config 4 (2 * L) n | m ≤ (blocks A δ).card} := by
  have he : {A : Config 4 (2*L) n | m ≤ (blocks A δ).card} =
      ⋃ B : Finset (FinBox 4 L), ⋃ (_ : m ≤ B.card), sector n δ B := by
    ext A
    simp [sector]
  rw [he]
  exact MeasurableSet.iUnion fun B => MeasurableSet.iUnion fun _ => measurable_sector B

/-- Layer-cake formula with finitely many integer levels. -/
theorem integral_blockCount_tail (μ : Measure (Config 4 (2 * L) n)) [IsFiniteMeasure μ] :
    ∫ A, ((blocks A δ).card : ℝ) ∂μ =
      ∑ m ∈ Ico 1 (L^4+1), μ.real {A | m ≤ (blocks A δ).card} := by
  classical
  let E (m : ℕ) := {A : Config 4 (2*L) n | m ≤ (blocks A δ).card}
  have he (A : Config 4 (2*L) n) : ((blocks A δ).card : ℝ) =
      ∑ m ∈ Ico 1 (L^4+1), (E m).indicator 1 A := by
    have hc := (card_le_univ (blocks A δ)).trans_eq (card_sites L)
    have hfilter : (Ico 1 (L^4+1)).filter (fun m => m ≤ (blocks A δ).card) =
        Ico 1 ((blocks A δ).card+1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      omega
    simp only [E, Set.indicator, Set.mem_setOf_eq, Pi.one_apply, sum_boole, hfilter,
      Nat.card_Ico, Nat.add_sub_cancel]
  conv_lhs => arg 2; ext A; rw [he]
  rw [integral_finset_sum _ (f := fun m => (E m).indicator 1)
    (fun m _ => (integrable_const (1 : ℝ)).indicator (measurable_blockCount_ge m))]
  exact sum_congr rfl fun m _ => integral_indicator_one (measurable_blockCount_ge m)

/-- The one-defect threshold pays for every positive integer level. -/
theorem expected_blocks_le (hd : 0 < δ) (hb : 0 < β) (ht : threshold (2 * L) n 1 δ ≤ β) :
    ∫ A, ((blocks A δ).card : ℝ) ∂(gibbs (2 * L) n β)
      ≤ penalty n 1 β δ / (1 - penalty n 1 β δ) := by
  rw [integral_blockCount_tail]
  have hp : 0 ≤ penalty n 1 β δ := (Real.exp_pos _).le
  have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := L^4+1) hp (penalty_lt_one one_pos hb hd)
  rw [pow_one] at h
  refine le_trans (sum_le_sum fun m hm => ?_) h
  have hm' : 0 < m := (mem_Ico.mp hm).1
  refine (peierls_count hm' hd hb.le ((threshold_le_one _ _ hm' hd).trans ht)).trans_eq ?_
  rw [penalty, penalty, ← Real.exp_nat_mul]
  congr 1
  ring

end YangMills.RG.BalabanCubeBridge

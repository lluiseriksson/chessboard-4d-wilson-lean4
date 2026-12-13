import YangMills.RG.BalabanLatticeCube

/-! Local cube estimates from the normalized M4 bounds, followed by
summation over the four-dimensional periodic lattice. -/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset

variable {N L n : ℕ} [NeZero N] [NeZero L] [NeZero n]

theorem cubeFaceCost_hex (A : Config 4 N n) (Q : ConcreteCube N) :
    cubeFaceCost A Q = (latticeCube A Q).hex.faces := by
  simp only [cubeFaceCost, Sun.Cube.faces, Sun.Hex.faces, Sun.dim, Fintype.card_fin]

theorem cubeEqCost_hex (A : Config 4 N n) (Q : ConcreteCube N) :
    cubeEqCost A Q = (latticeCube A Q).hex.equators := by
  simp only [cubeEqCost, Sun.Cube.equators, Sun.Hex.equators, Sun.dim, Fintype.card_fin]

theorem cubeFaceCost_nonneg (A : Config 4 N n) (Q : ConcreteCube N) :
    0 ≤ cubeFaceCost A Q := by
  rw [cubeFaceCost, Sun.Cube.faces]
  exact div_nonneg (Sun.Hex.Sf_nonneg _) (Nat.cast_nonneg _)

theorem cubeExcessCeiling_nonneg (n : ℕ) : 0 ≤ cubeExcessCeiling n := by
  unfold cubeExcessCeiling
  split
  · norm_num
  · linarith [Real.neg_one_le_cos (Real.pi / n)]

/-- Only the four basepoints in cubeBlocks are needed to bound all six faces. -/
theorem good_coarseCube_faces {δ : ℝ} (A : Config 4 (2 * L) n) (Q : ConcreteCube L)
    (hQ : Q ∉ badCubes (blocks A δ)) :
    cubeFaceCost (blockMap L A) Q ≤ 48 * δ^2 / n := by
  have hd : Disjoint (cubeBlocks Q) (blocks A δ) := by
    simpa [badCubes] using hQ
  have h (p : ConcretePlaquette 4 L) (hp : p.site ∈ cubeBlocks Q) :
      defect (plaquetteHolonomy (blockMap L A) p) ≤ 8 * δ^2 / n := by
    apply coarse_face_of_good
    exact of_not_not fun hb => disjoint_left.mp hd hp ((mem_blocks _ _).mpr hb)
  rw [cubeFaceCost_eq (blockMap L A) Q (ax_lt _ (by decide)) (ax_lt _ (by decide))
    (ax_lt _ (by decide))]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (h _ ?_) (h _ ?_)) (h _ ?_)) (h _ ?_)) (h _ ?_)) (h _ ?_)).trans_eq ?_
  all_goals solve | simp [cubeBlocks] | ring

private theorem cancel_rank {r b f δ : ℝ} (hr : 0 < r) (hd : 0 ≤ δ)
    (hf : 0 ≤ f) (h : f ≤ 48 * δ^2 / r) :
    Real.sqrt (r*b) * (2 / (3*Real.sqrt 3)) * f * Real.sqrt f ≤
      (8/3) * Real.sqrt b * δ * f := by
  have he : 48 * δ^2 / r = (4 * Real.sqrt 3 * δ / Real.sqrt r)^2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have hs := Real.sqrt_le_sqrt (h.trans_eq he)
  rw [Real.sqrt_sq (by positivity)] at hs
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ Real.sqrt (r*b) * (2 / (3*Real.sqrt 3)) * f)).trans_eq ?_
  rw [Real.sqrt_mul hr.le]
  field_simp
  ring

/-- Lemma 3.5. -/
theorem good_coarseCube_shadow_le {L n : ℕ} [NeZero L] [NeZero n] (hn : 2 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ) (A : Config 4 (2 * L) n) (Q : ConcreteCube L)
    (hQ : Q ∉ badCubes (blocks A δ)) :
    cubeEqCost (blockMap L A) Q - 2 * cubeFaceCost (blockMap L A) Q
      ≤ (8 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ * cubeFaceCost (blockMap L A) Q := by
  let V := blockMap L A
  let U := latticeCube V Q
  have hm := (U.hex.special_bounds (by simpa using hn) (U.hex_SU (latticeCube_SU V Q))).2.1
  simp only [Sun.dim, Fintype.card_fin] at hm
  rw [cubeEqCost_hex, cubeFaceCost_hex]
  refine hm.trans (cancel_rank (by positivity) hd ?_ ?_)
  · rw [← cubeFaceCost_hex]
    exact cubeFaceCost_nonneg _ _
  · rw [← cubeFaceCost_hex]
    exact good_coarseCube_faces A Q hQ

/-- All-field ceiling: special_bounds (even n) and odd_gap (odd n). -/
theorem cubeShadow_le_ceiling {N n : ℕ} [NeZero N] [NeZero n] (hn : 2 ≤ n)
    (A : Config 4 N n) (Q : ConcreteCube N) :
    cubeEqCost A Q - 2 * cubeFaceCost A Q ≤ cubeExcessCeiling n := by
  let U := latticeCube A Q
  have hs := U.hex_SU (latticeCube_SU A Q)
  have hc : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [cubeEqCost_hex, cubeFaceCost_hex, cubeExcessCeiling]
  split
  · exact (U.hex.special_bounds hc hs).2.2.2
  · rename_i h
    have ho : Odd (Fintype.card (Fin n)) := by simpa using Nat.not_even_iff_odd.mp h
    simpa only [Sun.dim, Fintype.card_fin] using Sun.odd_gap hc ho U.hex hs

/-- Lemma 4.1. The slope improves the global M4 coefficient only for
δ < 1 / (4 √(Sun.beta n)). This is a pointwise, single-step estimate. -/
theorem blockMap_cubeShadow_pointwise {L n : ℕ} [NeZero L] [NeZero n] (hn : 2 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ) (A : Config 4 (2 * L) n) :
    totalEqCost n (blockMap L A) - 8 * BlockMono.totalWilsonCost n (blockMap L A)
      ≤ (32 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ * BlockMono.totalWilsonCost n (blockMap L A)
        + 16 * cubeExcessCeiling n * ((blocks A δ).card : ℝ) := by
  let V := blockMap L A
  let t := (8 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ
  let B := badCubes (blocks A δ)
  let C := cubeExcessCeiling n
  have ht : 0 ≤ t := by unfold t; positivity
  have hc : 0 ≤ C := cubeExcessCeiling_nonneg n
  have h (Q : ConcreteCube L) :
      cubeEqCost V Q - 2 * cubeFaceCost V Q ≤
        t * cubeFaceCost V Q + if Q ∈ B then C else 0 := by
    split
    · exact (cubeShadow_le_ceiling hn V Q).trans
        (le_add_of_nonneg_left (mul_nonneg ht (cubeFaceCost_nonneg V Q)))
    · rename_i hQ
      rw [add_zero]
      exact good_coarseCube_shadow_le hn hd A Q hQ
  have hs := sum_le_sum (s := univ) (fun Q _ => h Q)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_cubeFaceCost_eq,
    ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at hs
  have hB : (B.card : ℝ) ≤ 16 * (blocks A δ).card := by exact_mod_cast badCubes_card_le (blocks A δ)
  change totalEqCost n V - 8 * BlockMono.totalWilsonCost n V ≤
    (32 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ * BlockMono.totalWilsonCost n V +
      16 * C * ((blocks A δ).card : ℝ)
  unfold totalEqCost
  unfold t at hs
  linarith only [hs, mul_le_mul_of_nonneg_right hB hc]

omit [NeZero n] in
private theorem action_nonneg (U : Sun.G (Fin n)) : 0 ≤ Sun.action U := by
  simpa only [Sun.cost_action, inv_one, mul_one] using Sun.cost_nonneg U 1

theorem totalEqCost_bounds (V : Config 4 N n) :
    0 ≤ totalEqCost n V ∧ totalEqCost n V ≤ (32/3) * BlockMono.totalWilsonCost n V := by
  constructor
  · refine sum_nonneg fun Q _ => div_nonneg ?_ (Nat.cast_nonneg _)
    unfold Sun.Cube.Sh
    exact add_nonneg (add_nonneg (add_nonneg (action_nonneg _) (action_nonneg _))
      (action_nonneg _)) (action_nonneg _)
  · have h (Q : ConcreteCube N) : cubeEqCost V Q ≤ (8/3) * cubeFaceCost V Q := by
      rw [cubeEqCost, cubeFaceCost, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [((latticeCube V Q).global).1])
        (Nat.cast_nonneg _)
    refine (sum_le_sum (s := univ) (fun Q _ => h Q)).trans_eq ?_
    rw [← mul_sum, sum_cubeFaceCost_eq]
    ring

/-- Lemma 4.3. Needs only `Sun.Cube.global` (unitary, no determinant condition). -/
theorem joint_action_coercive {N n : ℕ} [NeZero N] [NeZero n]
    (γ : ℝ) (V : Config 4 N n) :
    (1 + (32 / 3) * min γ 0) * BlockMono.totalWilsonCost n V
      ≤ BlockMono.totalWilsonCost n V + γ * totalEqCost n V ∧
    BlockMono.totalWilsonCost n V + γ * totalEqCost n V
      ≤ (1 + (32 / 3) * max γ 0) * BlockMono.totalWilsonCost n V := by
  obtain ⟨hl,hu⟩ := totalEqCost_bounds V
  rcases le_total γ 0 with h|h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> linarith only [mul_le_mul_of_nonpos_left hu h, mul_nonpos_of_nonpos_of_nonneg h hl]
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hu h, mul_nonneg h hl]

end YangMills.RG.BalabanCubeBridge

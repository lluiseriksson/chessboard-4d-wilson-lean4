import Mathlib

/-!
# Abstract one-dimensional chessboard estimate on a cycle of even length

Patterns are functions `σ : Fin (2 * L) → V` assigning a content to each of the
`2 * L` cells of a cycle.  Reflection number `m` (`m < L`) exchanges the cells
`m, …, m + L - 1` with the remaining ones through `t ↦ 2 * m - 1 - t (mod 2 * L)`
and acts on contents by an involution `ι` (the identity for objects sitting in the
interior of a cell, a top/bottom swap for objects sitting in the boundary).

If a nonnegative functional `φ` on patterns satisfies the reflection
Cauchy–Schwarz inequality `φ σ ^ 2 ≤ φ (σ⁺) * φ (σ⁻)` for each of these
reflections, then `φ σ ≤ ∏ t, φ (diss t (σ t)) ^ (1 / (2 L))`, where `diss t v`
is the pattern obtained by disseminating the content `v` of cell `t` to all cells.

The proof is the usual extremal argument, made division-free by an
`ε`-regularisation of the weights.  No measure theory is used here.
-/

namespace YangMills.RG.Chessboard
open Finset

variable {L : ℕ} {V : Type*}

/-- The cells on the plus side of reflection number `m`. -/
def inPlus (L m : ℕ) (t : Fin (2 * L)) : Prop := m ≤ t.val ∧ t.val < m + L

instance (L m : ℕ) : DecidablePred (inPlus L m) := fun _ => instDecidableAnd

/-- Reflection of cells `t ↦ 2 m - 1 - t` modulo `2 L`. -/
def cellRefl (L m : ℕ) (hm : m < L) (t : Fin (2 * L)) : Fin (2 * L) :=
  ⟨if t.val + 1 ≤ 2 * m then 2 * m - 1 - t.val else 2 * L + 2 * m - 1 - t.val, by
    have := t.isLt
    split_ifs <;> omega⟩

theorem cellRefl_val (m : ℕ) (hm : m < L) (t : Fin (2 * L)) :
    (cellRefl L m hm t).val =
      if t.val + 1 ≤ 2 * m then 2 * m - 1 - t.val else 2 * L + 2 * m - 1 - t.val := rfl

theorem cellRefl_invol (m : ℕ) (hm : m < L) (t : Fin (2 * L)) :
    cellRefl L m hm (cellRefl L m hm t) = t := by
  apply Fin.ext
  have := t.isLt
  simp only [cellRefl_val]
  split_ifs <;> omega

theorem cellRefl_plus (m : ℕ) (hm : m < L) (t : Fin (2 * L)) :
    inPlus L m (cellRefl L m hm t) ↔ ¬ inPlus L m t := by
  have := t.isLt
  simp only [inPlus, cellRefl_val]
  split_ifs <;> omega

theorem cellRefl_parity (m : ℕ) (hm : m < L) (t : Fin (2 * L)) :
    (cellRefl L m hm t).val % 2 = (t.val + 1) % 2 := by
  have := t.isLt
  simp only [cellRefl_val]
  split_ifs <;> omega

/-- Keep the plus side and mirror it onto the minus side. -/
def reflPlus (ι : V → V) (m : ℕ) (hm : m < L) (σ : Fin (2 * L) → V) : Fin (2 * L) → V :=
  fun t => if inPlus L m t then σ t else ι (σ (cellRefl L m hm t))

/-- Keep the minus side and mirror it onto the plus side. -/
def reflMinus (ι : V → V) (m : ℕ) (hm : m < L) (σ : Fin (2 * L) → V) : Fin (2 * L) → V :=
  fun t => if inPlus L m t then ι (σ (cellRefl L m hm t)) else σ t

/-- Disseminate the content `v` of cell `t` to the whole cycle. -/
def diss (ι : V → V) (t : Fin (2 * L)) (v : V) : Fin (2 * L) → V :=
  fun s => if (s.val + t.val) % 2 = 0 then v else ι v

theorem diss_diss {ι : V → V} (hι : Function.Involutive ι) (t t0 : Fin (2 * L)) (v : V) :
    diss ι t (diss ι t0 v t) = diss ι t0 v := by
  funext s
  simp only [diss]
  by_cases h1 : (t.val + t0.val) % 2 = 0 <;> by_cases h2 : (s.val + t.val) % 2 = 0 <;>
    by_cases h3 : (s.val + t0.val) % 2 = 0 <;> simp only [h1, h2, h3, if_true, if_false, hι v] <;>
    omega

theorem diss_refl {ι : V → V} (hι : Function.Involutive ι) (m : ℕ) (hm : m < L)
    (t : Fin (2 * L)) (v : V) :
    diss ι t (ι v) = diss ι (cellRefl L m hm t) v := by
  funext s
  have hp := cellRefl_parity m hm t
  simp only [diss]
  by_cases h1 : (s.val + t.val) % 2 = 0 <;>
    by_cases h2 : (s.val + (cellRefl L m hm t).val) % 2 = 0 <;>
    simp only [h1, h2, if_true, if_false, hι v] <;> omega

private theorem eq_of_mul_eq {a b A B : ℝ} (ha : a ≤ A) (hb : b ≤ B) (hb0 : 0 ≤ b)
    (hA : 0 < A) (hB : 0 < B) (h : A * B ≤ a * b) : a = A ∧ b = B := by
  have ha0 : 0 < a := by
    by_contra hneg
    have : a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hb0
    nlinarith [mul_pos hA hB]
  constructor
  · by_contra hne
    have hlt : a < A := lt_of_le_of_ne ha hne
    nlinarith [mul_le_mul_of_nonneg_left hb ha0.le, mul_lt_mul_of_pos_right hlt hB]
  · by_contra hne
    have hlt : b < B := lt_of_le_of_ne hb hne
    nlinarith [mul_le_mul_of_nonneg_right ha hb0, mul_lt_mul_of_pos_left hlt hA,
      mul_le_mul_of_nonneg_right ha hB.le, mul_lt_mul_of_pos_left hlt ha0]

section weights
variable (ι : V → V) (b : Fin (2 * L) → V → ℝ)

private theorem weight_plus (hb : ∀ m (hm : m < L) t v, b t (ι v) = b (cellRefl L m hm t) v)
    (m : ℕ) (hm : m < L) (σ : Fin (2 * L) → V) :
    ∏ t, b t (reflPlus ι m hm σ t) = (∏ t ∈ univ.filter (inPlus L m), b t (σ t)) ^ 2 := by
  simp only [reflPlus]
  have h (t : Fin (2 * L)) : b t (if inPlus L m t then σ t else ι (σ (cellRefl L m hm t))) =
      if inPlus L m t then b t (σ t) else b (cellRefl L m hm t) (σ (cellRefl L m hm t)) := by
    split_ifs
    · rfl
    · exact hb m hm t _
  simp_rw [h]
  rw [prod_ite, sq]
  congr 1
  refine prod_nbij' (cellRefl L m hm) (cellRefl L m hm) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (cellRefl_plus m hm t).mpr (mem_filter.mp ht).2⟩
  · intro t ht
    refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
    exact (cellRefl_plus m hm t).mp h (mem_filter.mp ht).2
  · intro t _
    exact cellRefl_invol m hm t
  · intro t _
    exact cellRefl_invol m hm t
  · intro t _
    rfl

private theorem weight_minus (hb : ∀ m (hm : m < L) t v, b t (ι v) = b (cellRefl L m hm t) v)
    (m : ℕ) (hm : m < L) (σ : Fin (2 * L) → V) :
    ∏ t, b t (reflMinus ι m hm σ t) =
      (∏ t ∈ univ.filter (fun t => ¬ inPlus L m t), b t (σ t)) ^ 2 := by
  simp only [reflMinus]
  have h (t : Fin (2 * L)) : b t (if inPlus L m t then ι (σ (cellRefl L m hm t)) else σ t) =
      if inPlus L m t then b (cellRefl L m hm t) (σ (cellRefl L m hm t)) else b t (σ t) := by
    split_ifs
    · exact hb m hm t _
    · rfl
  simp_rw [h]
  rw [prod_ite, sq]
  congr 1
  refine prod_nbij' (cellRefl L m hm) (cellRefl L m hm) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
    exact (cellRefl_plus m hm t).mp h (mem_filter.mp ht).2
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (cellRefl_plus m hm t).mpr (mem_filter.mp ht).2⟩
  · intro t _
    exact cellRefl_invol m hm t
  · intro t _
    exact cellRefl_invol m hm t
  · intro t _
    rfl

private theorem weight_mul (hb : ∀ m (hm : m < L) t v, b t (ι v) = b (cellRefl L m hm t) v)
    (m : ℕ) (hm : m < L) (σ : Fin (2 * L) → V) :
    (∏ t, b t (reflPlus ι m hm σ t)) * (∏ t, b t (reflMinus ι m hm σ t)) =
      (∏ t, b t (σ t)) ^ 2 := by
  rw [weight_plus ι b hb, weight_minus ι b hb, ← mul_pow,
    prod_filter_mul_prod_filter_not]

end weights

/-- The regularised form of the chessboard estimate. -/
private theorem chessboard_eps [Fintype V] (hL : 0 < L) {ι : V → V}
    (hι : Function.Involutive ι) (φ : (Fin (2 * L) → V) → ℝ) (h0 : ∀ σ, 0 ≤ φ σ)
    (hCS : ∀ m (hm : m < L) σ, φ σ ^ 2 ≤ φ (reflPlus ι m hm σ) * φ (reflMinus ι m hm σ))
    {ε : ℝ} (hε : 0 < ε) (σ : Fin (2 * L) → V) :
    φ σ ≤ ∏ t, (φ (diss ι t (σ t)) ^ (((2 * L : ℕ) : ℝ)⁻¹) + ε) := by
  classical
  let b : Fin (2 * L) → V → ℝ := fun t v => φ (diss ι t v) ^ (((2 * L : ℕ) : ℝ)⁻¹) + ε
  have hbpos (t v) : 0 < b t v := add_pos_of_nonneg_of_pos (Real.rpow_nonneg (h0 _) _) hε
  have hb : ∀ m (hm : m < L) t v, b t (ι v) = b (cellRefl L m hm t) v := by
    intro m hm t v
    change φ (diss ι t (ι v)) ^ _ + ε = φ (diss ι (cellRefl L m hm t) v) ^ _ + ε
    rw [diss_refl hι m hm]
  let w : (Fin (2 * L) → V) → ℝ := fun σ => ∏ t, b t (σ t)
  have hw (σ) : 0 < w σ := prod_pos fun t _ => hbpos t _
  change φ σ ≤ w σ
  obtain ⟨σm, -, hmax⟩ := exists_max_image (univ : Finset (Fin (2 * L) → V))
    (fun σ => φ σ / w σ) ⟨σ, mem_univ _⟩
  set R := φ σm / w σm with hR
  have hR0 : 0 ≤ R := div_nonneg (h0 _) (hw _).le
  have hle (τ) : φ τ ≤ R * w τ := by
    have := hmax τ (mem_univ _)
    rwa [div_le_iff₀ (hw τ)] at this
  suffices hR1 : R ≤ 1 from (hle σ).trans (by nlinarith [hw σ])
  rcases hR0.eq_or_lt with hz | hpos
  · rw [← hz]; exact zero_le_one
  -- closure of the set of maximisers under both reflections
  have hclos (τ) (hτ : φ τ = R * w τ) (m : ℕ) (hm : m < L) :
      φ (reflPlus ι m hm τ) = R * w (reflPlus ι m hm τ) ∧
      φ (reflMinus ι m hm τ) = R * w (reflMinus ι m hm τ) := by
    have hmul : w (reflPlus ι m hm τ) * w (reflMinus ι m hm τ) = w τ ^ 2 :=
      weight_mul ι b hb m hm τ
    refine eq_of_mul_eq (hle _) (hle _) (h0 _) (mul_pos hpos (hw _)) (mul_pos hpos (hw _)) ?_
    calc R * w (reflPlus ι m hm τ) * (R * w (reflMinus ι m hm τ))
        = R ^ 2 * (w (reflPlus ι m hm τ) * w (reflMinus ι m hm τ)) := by ring
      _ = (R * w τ) ^ 2 := by rw [hmul]; ring
      _ = φ τ ^ 2 := by rw [hτ]
      _ ≤ _ := hCS m hm τ
  have hσm : φ σm = R * w σm := by
    rw [hR, div_mul_cancel₀ _ (hw σm).ne']
  let z : Fin (2 * L) := ⟨0, by omega⟩
  let v := σm z
  let par : Fin (2 * L) → V := fun s => if s.val % 2 = 0 then v else ι v
  have hrun : ∀ m, 1 ≤ m → m ≤ L →
      ∃ τ, φ τ = R * w τ ∧ ∀ s : Fin (2 * L), s.val < m → τ s = par s := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _
      refine ⟨σm, hσm, fun s hs => ?_⟩
      have hsz : s = z := Fin.ext (by change s.val = 0; omega)
      subst hsz
      simp [par, v, z]
    | succ m hm1 ih =>
      intro hmL
      have hm : m < L := by omega
      obtain ⟨τ, hτ, hτr⟩ := ih hm.le
      refine ⟨reflMinus ι m hm τ, (hclos τ hτ m hm).2, fun s hs => ?_⟩
      by_cases hsm : s.val < m
      · have hn : ¬ inPlus L m s := fun h => by have := h.1; omega
        simp only [reflMinus, hn, if_false]
        exact hτr s hsm
      · have hsm' : s.val = m := by omega
        have hp : inPlus L m s := ⟨by omega, by omega⟩
        have hval : (cellRefl L m hm s).val = m - 1 := by
          rw [cellRefl_val, if_pos (by omega)]; omega
        simp only [reflMinus, hp, if_true]
        rw [hτr _ (by omega)]
        simp only [par, hval]
        by_cases he : m % 2 = 0
        · rw [if_neg (by omega), if_pos (by omega), hι]
        · rw [if_pos (by omega), if_neg (by omega)]
  obtain ⟨τ, hτ, hτr⟩ := hrun L hL le_rfl
  have hfin : reflPlus ι 0 hL τ = diss ι z v := by
    funext s
    have hs := s.isLt
    by_cases hp : inPlus L 0 s
    · simp only [reflPlus, hp, if_true]
      rw [hτr s (by have := hp.2; omega)]
      simp only [par, diss, z, add_zero]
    · have hsL : L ≤ s.val := by
        by_contra h
        exact hp ⟨Nat.zero_le _, by omega⟩
      have hval : (cellRefl L 0 hL s).val = 2 * L - 1 - s.val := by
        rw [cellRefl_val, if_neg (by omega)]; omega
      simp only [reflPlus, hp, if_false]
      rw [hτr _ (by omega)]
      simp only [par, diss, z, add_zero, hval]
      by_cases he : s.val % 2 = 0
      · rw [if_neg (by omega), if_pos he, hι]
      · rw [if_pos (by omega), if_neg he]
  have hD := (hclos τ hτ 0 hL).1
  rw [hfin] at hD
  have hwD : w (diss ι z v) = (φ (diss ι z v) ^ (((2 * L : ℕ) : ℝ)⁻¹) + ε) ^ (2 * L) := by
    change ∏ t, (φ (diss ι t (diss ι z v t)) ^ _ + ε) = _
    simp_rw [diss_diss hι]
    rw [prod_const, card_univ, Fintype.card_fin]
  have hφD : φ (diss ι z v) ≤ w (diss ι z v) := by
    rw [hwD]
    calc φ (diss ι z v) = (φ (diss ι z v) ^ (((2 * L : ℕ) : ℝ)⁻¹)) ^ (2 * L) :=
          (Real.rpow_inv_natCast_pow (h0 _) (by omega)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (h0 _) _) (by linarith) _
  rw [hD] at hφD
  by_contra hgt
  have := mul_lt_mul_of_pos_right (not_le.mp hgt) (hw (diss ι z v))
  linarith

/-- **Abstract chessboard estimate** on a cycle with `2 * L` cells. -/
theorem chessboard [Fintype V] (hL : 0 < L) {ι : V → V}
    (hι : Function.Involutive ι) (φ : (Fin (2 * L) → V) → ℝ) (h0 : ∀ σ, 0 ≤ φ σ)
    (hCS : ∀ m (hm : m < L) σ, φ σ ^ 2 ≤ φ (reflPlus ι m hm σ) * φ (reflMinus ι m hm σ))
    (σ : Fin (2 * L) → V) :
    φ σ ≤ ∏ t, φ (diss ι t (σ t)) ^ (((2 * L : ℕ) : ℝ)⁻¹) := by
  have hc : Continuous fun ε : ℝ => ∏ t, (φ (diss ι t (σ t)) ^ (((2 * L : ℕ) : ℝ)⁻¹) + ε) :=
    continuous_finset_prod _ fun t _ => continuous_const.add continuous_id
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact chessboard_eps hL hι φ h0 hCS hε σ

end YangMills.RG.Chessboard

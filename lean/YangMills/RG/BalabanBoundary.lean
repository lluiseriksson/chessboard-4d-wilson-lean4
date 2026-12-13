import YangMills.RG.BalabanSplit

/-!
# Boundary fluctuations about the actual coarse field

The tree gauge puts the coarse field on the second sublink. Moving that
sublink transversely across a good pair of blocks costs one plaquette
and two internal edges per step. No smallness of the coarse link itself
is required, including at the periodic seam.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette GaugeConfig Finset
open scoped Matrix.Norms.Frobenius
variable {L n : ℕ} [NeZero L] [NeZero n]

theorem corner_cross (y : FinBox 4 L) {s : Axes} {i : Fin 4} (hi : i ∉ s) :
    (corner y (insert i s)).shift i = corner (y.shift i) s := by
  funext j
  by_cases h : j = i
  · subst j
    have hh := congrFun (coarseSiteEmbed_shift y i).symm i
    rw [corner_insert y hi]
    simpa [corner, coarseSiteEmbed, FinBox.shift, hi] using hh
  · simp [corner, FinBox.shift, h]

theorem radius_comm (a b : SU n) : radius (a*b) = radius (b*a) := by
  have hh := cost_comm a b
  rw [cost_eq, cost_eq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

theorem side_difference (a b c d : SU n) :
    radius (c*a⁻¹) ≤ radius (a*b*c⁻¹*d⁻¹) + radius d + radius b := by
  have h := radius_mul (a*b*c⁻¹*d⁻¹) d
  rw [inv_mul_cancel_right] at h
  have hh := radius_mul (a*b*c⁻¹) (c*b⁻¹*c⁻¹)
  rw [show a*b*c⁻¹*(c*b⁻¹*c⁻¹) = a*c⁻¹ by group,
    radius_comm (c*b⁻¹) c⁻¹, inv_mul_cancel_left, radius_inv] at hh
  rw [← radius_inv, mul_inv_rev, inv_inv]
  exact hh.trans (add_le_add_left h _)

def stepLink (A : Config 4 (2*L) n) (x : FinBox 4 (2*L)) (i : Fin 4) :=
  A (⟨x,i,true⟩ : ConcreteEdge 4 (2*L))

def square (A : Config 4 (2*L) n) (x : FinBox 4 (2*L)) (i j : Fin 4) :=
  stepLink A x i * stepLink A (x.shift i) j *
    (stepLink A (x.shift j) i)⁻¹ * (stepLink A x j)⁻¹

omit [NeZero n] in
theorem square_eq (A : Config 4 (2*L) n) (x : FinBox 4 (2*L)) {i j : Fin 4} (h : i < j) :
    square A x i j = plaquetteHolonomy A (⟨x,i,j,h⟩ : ConcretePlaquette 4 (2*L)) := by
  obtain ⟨z,rfl⟩ := gaugeConfigEquiv.surjective A
  rw [links_hol]
  rfl

theorem square_bound {A : Config 4 (2*L) n} {δ : ℝ} {y : FinBox 4 L}
    (hy : Good A δ y) (s : Axes) {i j : Fin 4} (h : i ≠ j) :
    radius (square (fixed A) (corner y s) i j) ≤ δ := by
  have aux {a b : Fin 4} (hab : a < b) :
      radius (square (fixed A) (corner y s) a b) ≤ δ := by
    rw [square_eq _ _ hab, fixed_radius]
    exact hy _ (base_corner _ _)
  rcases lt_or_gt_of_ne h with h | h
  · exact aux h
  · rw [show square (fixed A) (corner y s) i j = (square (fixed A) (corner y s) j i)⁻¹ by
          unfold square; group, radius_inv]
    exact aux h

def coarse (A : Config 4 (2*L) n) (y : FinBox 4 L) (i : Fin 4) :=
  blockMap L A (⟨y,i,true⟩ : ConcreteEdge 4 L)

theorem transverse {A : Config 4 (2*L) n} {δ : ℝ} {y : FinBox 4 L} {i : Fin 4}
    (hd : 0 ≤ δ) (hy : Good A δ y) (hz : Good A δ (y.shift i))
    (s : Axes) (hi : i ∉ s) :
    radius (link (fixed A) y (insert i s) i * (coarse A y i)⁻¹) ≤
      s.card * ((s.card : ℝ) + 1) * δ := by
  induction s using Finset.induction_on with
  | empty =>
    have h : link (fixed A) y (insert i ∅) i = coarse A y i := by
      rw [link, corner_insert y (notMem_empty i), corner_empty]
      exact (fixed_sublinks A y i).2
    rw [h, mul_inv_cancel, radius_one]
    simp
  | @insert j s hj ih =>
    obtain ⟨hne,hi'⟩ := not_or.mp (mt mem_insert.mpr hi)
    have hj' : j ∉ insert i s := mt mem_insert.mp (not_or.mpr ⟨Ne.symm hne,hj⟩)
    let a := link (fixed A) y (insert i s) i
    let b := link (fixed A) (y.shift i) s j
    let c := link (fixed A) y (insert i (insert j s)) i
    let d := link (fixed A) y (insert i s) j
    have hf : radius (a*b*c⁻¹*d⁻¹) ≤ δ := by
      have hh := square_bound hy (insert i s) hne
      rw [square, corner_cross y hi', ← corner_insert y hj', insert_comm j i] at hh
      exact hh
    have hb : radius b ≤ s.card * δ := link_bound A _ hd hz.small s j hj
    have hd' : radius d ≤ ((s.card:ℝ)+1) * δ := by
      have hh := link_bound A _ hd hy.small _ j hj'
      rwa [card_insert_of_notMem hi', Nat.cast_add, Nat.cast_one] at hh
    have hc := (side_difference a b c d).trans (add_le_add (add_le_add hf hd') hb)
    have ht := radius_mul (c*a⁻¹) (a*(coarse A y i)⁻¹)
    rw [← mul_assoc, inv_mul_cancel_right] at ht
    refine ht.trans ((add_le_add hc (ih hi')).trans_eq ?_)
    rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    ring

theorem boundary_bound {A : Config 4 (2*L) n} {δ : ℝ} {y : FinBox 4 L} {i : Fin 4}
    (hd : 0 ≤ δ) (hy : Good A δ y) (hz : Good A δ (y.shift i))
    (s : Axes) (hi : i ∈ s) :
    radius (link (fixed A) y s i * (coarse A y i)⁻¹) ≤ 12 * δ := by
  have h := transverse hd hy hz (s.erase i) (notMem_erase i s)
  rw [insert_erase hi] at h
  have hs : ((s.erase i).card : ℝ) ≤ 3 := by
    have hh := card_le_univ s
    rw [Fintype.card_fin] at hh
    exact_mod_cast (show (s.erase i).card ≤ 3 by rw [card_erase_of_mem hi]; omega)
  have hn : (0:ℝ) ≤ (s.erase i).card := by positivity
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) hd)

end YangMills.RG.Balaban

import YangMills.RG.BalabanTree
import YangMills.RG.BalabanChart

/-!
# Curvature controls the axial representative

Only plaquettes internal to the 16-site block are used. Stripping the
last axis from a corner either exhibits a tree edge or costs one face.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette GaugeConfig Finset
open scoped Matrix.Norms.Frobenius
variable {L n : ℕ} [NeZero L] [NeZero n]

def inside (y : FinBox 4 L) (p : ConcretePlaquette 4 (2*L)) : Prop :=
  base p.site = y ∧ p.dir1 ∉ offset p.site ∧ p.dir2 ∉ offset p.site

def Small (A : Config 4 (2*L) n) (δ : ℝ) (y : FinBox 4 L) : Prop :=
  ∀ p, inside y p → radius (plaquetteHolonomy A p) ≤ δ

omit [NeZero n] [NeZero L] in
theorem inside_face (y : FinBox 4 L) {s : Axes} {i j : Fin 4} (h : i < j)
    (hi : i ∉ s) (hj : j ∉ s) : inside y ⟨corner y s, i, j, h⟩ := by
  simp [inside, base_corner, offset_corner, hi, hj]

theorem fixed_radius (A : Config 4 (2*L) n) (p : ConcretePlaquette 4 (2*L)) :
    radius (plaquetteHolonomy (fixed A) p) = radius (plaquetteHolonomy A p) := by
  have hc : cost (plaquetteHolonomy (fixed A) p) = cost (plaquetteHolonomy A p) := by
    rw [fixed, plaquetteHolonomy_gaugeAct, cost_comm _ (_⁻¹), inv_mul_cancel_left]
  rw [cost_eq, cost_eq] at hc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

omit [NeZero n] in
theorem face_links (A : Config 4 (2*L) n) (y : FinBox 4 L)
    {s : Axes} {i j : Fin 4} (h : i < j) (hi : i ∉ s) (hj : j ∉ s) :
    plaquetteHolonomy A (⟨corner y s, i, j, h⟩ : ConcretePlaquette 4 (2*L)) =
      link A y s i * link A y (insert i s) j * (link A y (insert j s) i)⁻¹ *
        (link A y s j)⁻¹ := by
  obtain ⟨x,rfl⟩ := gaugeConfigEquiv.surjective A
  rw [links_hol, link, link, link, link, corner_insert y hi, corner_insert y hj]
  rfl

omit [NeZero n] in
theorem radius_one : radius (1 : SU n) = 0 := by
  change ‖(1 : Mat n) - 1‖ = 0
  rw [sub_self, norm_zero]

theorem link_bound (A : Config 4 (2*L) n) (y : FinBox 4 L) {δ : ℝ}
    (hd : 0 ≤ δ) (hs : Small A δ y) (s : Axes) (i : Fin 4) (hi : i ∉ s) :
    radius (link (fixed A) y s i) ≤ s.card * δ := by
  induction s using Finset.induction_on_max with
  | empty => simp [tree_edge A y (s:=∅) (i:=i) (by simp), radius_one]
  | insert j s hj ih =>
    obtain ⟨hne,hi'⟩ := not_or.mp (mt mem_insert.mpr hi)
    have hj' : j ∉ s := fun h => (hj j h).false
    rcases lt_or_gt_of_ne hne with hij | hij
    · have hp := hs _ (inside_face y hij hi' hj')
      rw [← fixed_radius A, face_links _ y hij hi' hj',
        tree_edge A y hj, tree_edge A y (s:=insert i s) (i:=j) (by
          intro k hk
          rcases mem_insert.mp hk with rfl | hk
          · exact hij
          · exact hj k hk), inv_one, mul_one, mul_one] at hp
      let a := link (fixed A) y s i
      let b := link (fixed A) y (insert j s) i
      have ht : radius b ≤ radius (a*b⁻¹) + radius a := by
        have h := radius_mul (a*b⁻¹)⁻¹ a
        rwa [radius_inv, show (a*b⁻¹)⁻¹ * a = b by group] at h
      rw [card_insert_of_notMem hj', Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact ht.trans (add_le_add hp (ih hi'))
    · rw [tree_edge A y (i:=i) (s:=insert j s) (by
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact hij
        · exact (hj k hk).trans hij), radius_one]
      positivity

/-- All 32 internal links. Boundary links carrying the coarse field are
excluded by i ∉ s. -/
theorem axial_bound (A : Config 4 (2*L) n) (y : FinBox 4 L) {δ : ℝ}
    (hd : 0 ≤ δ) (hs : Small A δ y) (s : Axes) (i : Fin 4) (hi : i ∉ s) :
    radius (link (fixed A) y s i) ≤ 3 * δ := by
  have h := card_le_univ (insert i s)
  rw [card_insert_of_notMem hi, Fintype.card_fin] at h
  exact (link_bound A y hd hs s i hi).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show s.card ≤ 3 by omega)) hd)

theorem small_block (A : Config 4 (2*L) n) (y : FinBox 4 L) {δ : ℝ}
    (hd : 0 ≤ δ) (hs : Small A δ y) (hc : 3*δ < 2) (hw : (n : ℝ)*(3*δ)^2 < 16) :
    blockMap L (fixed A) = blockMap L A ∧
    (∀ p, inside y p → Controlled (plaquetteHolonomy A p) δ) ∧
    ∀ s i, i ∉ s → radius (link (fixed A) y s i) ≤ 3*δ ∧
      Controlled (link (fixed A) y s i) (3*δ) := by
  refine ⟨block_fixed A, fun p hp => controlled _ (hs p hp) (by linarith) ?_, fun s i hi => ?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd (by linarith : δ ≤ 3*δ) 2) (by positivity)) hw
  · have h := axial_bound A y hd hs s i hi
    exact ⟨h, controlled _ h hc hw⟩

end YangMills.RG.Balaban

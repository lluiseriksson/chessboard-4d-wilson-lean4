import YangMills.RG.BalabanCubeBridge
import YangMills.RG.BalabanReflection

/-!
# The chessboard estimate for plaquettes of one coordinate plane

Site-plane reflection positivity of the Wilson law on the torus of side `2 * L`
is iterated in the four coordinate directions.  In the two directions spanned by
the plane the plaquettes occupy cells between consecutive reflection planes; in
the two orthogonal directions they sit inside the reflection planes and are
disseminated to every second layer only.  The outcome is the chessboard estimate

`P (all plaquettes of S large) ≤ ∏ x ∈ S, P (parity class of x large) ^ (1 / (2 L) ^ 4)`

for every family `S` of plaquettes of one coordinate plane, every real `β`, and
every `L ≥ 1`.  The parity class of a plaquette consists of the `4 L ^ 4`
plaquettes of the same plane whose two orthogonal coordinates have the same
parity.  Combined with the Peierls bound for a parity class this gives
volume-uniform Peierls bounds with no chessboard hypothesis.
-/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset
open YangMills.RG.Chessboard

variable {L n : ℕ} [NeZero L] [NeZero n]

/-- The plaquettes of the plane `π` based at the sites of `S`. -/
def siteFaces (π : BlockMono.Plane 4) (S : Finset (FinBox 4 (2 * L))) :
    Finset (ConcretePlaquette 4 (2 * L)) :=
  S.image (fun x => ⟨x, π.1.1, π.1.2, π.2⟩)

/-- Whether direction `k` is spanned by the plane. -/
def cellDir (π : BlockMono.Plane 4) (k : Fin 4) : Bool := decide (k = π.1.1 ∨ k = π.1.2)

/-- The probability that all plaquettes of the plane `π` based at `S` are large. -/
def planeProb (n : ℕ) [NeZero n] (β δ : ℝ) (π : BlockMono.Plane 4)
    (S : Finset (FinBox 4 (2 * L))) : ℝ :=
  (gibbs (2 * L) n β).real (bad n δ (siteFaces π S))

theorem planeProb_nonneg (β δ : ℝ) (π : BlockMono.Plane 4) (S : Finset (FinBox 4 (2 * L))) :
    0 ≤ planeProb n β δ π S := measureReal_nonneg

theorem planeProb_empty (β δ : ℝ) (π : BlockMono.Plane 4) :
    planeProb (L := L) n β δ π ∅ = 1 := by
  have h : bad n δ (siteFaces (L := L) π ∅) = Set.univ := by
    ext A; simp [bad, siteFaces]
  rw [planeProb, h]
  exact probReal_univ

omit [NeZero L] in
theorem siteFaces_union (π : BlockMono.Plane 4) (S T : Finset (FinBox 4 (2 * L))) :
    siteFaces π (S ∪ T) = siteFaces π S ∪ siteFaces π T := image_union _ _

omit [NeZero L] in
theorem siteFaces_refl (π : BlockMono.Plane 4) (k : Fin 4) (m : ℕ) (hm : m < L)
    (S : Finset (FinBox 4 (2 * L))) :
    siteFaces π (S.image (reflSite k m hm (cellDir π k))) =
      (siteFaces π S).image (plRefl k m hm) := by
  simp only [siteFaces, image_image]
  rfl

/-- The base site lies in the closed plus half of reflection `(k, m)`. -/
def SitePlus (π : BlockMono.Plane 4) (k : Fin 4) (m : ℕ) (x : FinBox 4 (2 * L)) : Prop :=
  if cellDir π k = true then inPlus L m (x k) else m ≤ (x k).val ∧ (x k).val ≤ m + L

omit [NeZero L] in
theorem closedPlus_of_sitePlus {π : BlockMono.Plane 4} {k : Fin 4} {m : ℕ}
    {x : FinBox 4 (2 * L)} (h : SitePlus π k m x) :
    ClosedPlus k m ⟨x, π.1.1, π.1.2, π.2⟩ := by
  unfold SitePlus cellDir at h
  unfold ClosedPlus
  by_cases hc : k = π.1.1 ∨ k = π.1.2
  · simpa [hc] using h
  · simpa [hc] using h

/-- Reflection Cauchy–Schwarz for families of plaquettes of one plane. -/
theorem site_cs (β δ : ℝ) (π : BlockMono.Plane 4) (k : Fin 4) (m : ℕ) (hm : m < L)
    (S T : Finset (FinBox 4 (2 * L))) (hS : ∀ x ∈ S, SitePlus π k m x)
    (hT : ∀ x ∈ T, SitePlus π k m x) :
    planeProb n β δ π (S ∪ T.image (reflSite k m hm (cellDir π k))) ^ 2 ≤
      planeProb n β δ π (S ∪ S.image (reflSite k m hm (cellDir π k))) *
      planeProb n β δ π (T ∪ T.image (reflSite k m hm (cellDir π k))) := by
  simp only [planeProb, siteFaces_union, siteFaces_refl]
  refine gibbs_reflection_cs k m hm β δ _ _ ?_ ?_
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact closedPlus_of_sitePlus (hS x hx)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact closedPlus_of_sitePlus (hT x hx)

/-! ### Patterns in one direction -/

/-- The origin of a coordinate axis. -/
def fz (L : ℕ) [NeZero L] : Fin (2 * L) := ⟨0, by have := NeZero.pos L; omega⟩

/-- Forget coordinate `k`. -/
def nrm (k : Fin 4) (x : FinBox 4 (2 * L)) : FinBox 4 (2 * L) := Function.update x k (fz L)

/-- Cyclic predecessor. -/
def prd (t : Fin (2 * L)) : Fin (2 * L) :=
  ⟨if t.val = 0 then 2 * L - 1 else t.val - 1, by have := t.isLt; split_ifs <;> omega⟩

omit [NeZero L] in
theorem prd_val (t : Fin (2 * L)) :
    (prd t).val = if t.val = 0 then 2 * L - 1 else t.val - 1 := rfl

omit [NeZero L] in
theorem prd_siteRefl (m : ℕ) (hm : m < L) (t : Fin (2 * L)) :
    prd (siteRefl L m hm t) = cellRefl L m hm t := by
  apply Fin.ext
  have := t.isLt
  simp only [prd_val, siteRefl_val, cellRefl_val]
  split_ifs <;> omega

omit [NeZero L] in
theorem siteRefl_eq (m : ℕ) (hm : m < L) (t : Fin (2 * L)) :
    siteRefl L m hm t = cellRefl L m hm (prd t) := by
  apply Fin.ext
  have := t.isLt
  simp only [prd_val, siteRefl_val, cellRefl_val]
  split_ifs <;> omega

/-- Contents of a cell: plaquettes at its bottom and at its top. -/
abbrev Cell (L : ℕ) := Finset (FinBox 4 (2 * L)) × Finset (FinBox 4 (2 * L))

/-- The action of a reflection on the content of a cell. -/
def swapι (c : Bool) : Cell L → Cell L := if c then id else Prod.swap

omit [NeZero L] in
theorem swapι_invol (c : Bool) : Function.Involutive (swapι (L := L) c) := by
  intro v
  cases c <;> simp [swapι]

/-- The family of base sites described by a pattern in direction `k`. -/
def realize (c : Bool) (k : Fin 4) (σ : Fin (2 * L) → Cell L) : Finset (FinBox 4 (2 * L)) :=
  univ.filter fun x => nrm k x ∈ (σ (x k)).1 ∨ (c = false ∧ nrm k x ∈ (σ (prd (x k))).2)

/-- The part of a pattern carried by the plus cells. -/
def plusPart (c : Bool) (k : Fin 4) (m : ℕ) (σ : Fin (2 * L) → Cell L) :
    Finset (FinBox 4 (2 * L)) :=
  univ.filter fun x => (inPlus L m (x k) ∧ nrm k x ∈ (σ (x k)).1) ∨
    (c = false ∧ inPlus L m (prd (x k)) ∧ nrm k x ∈ (σ (prd (x k))).2)

/-- The part of a pattern carried by the minus cells. -/
def minusPart (c : Bool) (k : Fin 4) (m : ℕ) (σ : Fin (2 * L) → Cell L) :
    Finset (FinBox 4 (2 * L)) :=
  univ.filter fun x => (¬ inPlus L m (x k) ∧ nrm k x ∈ (σ (x k)).1) ∨
    (c = false ∧ ¬ inPlus L m (prd (x k)) ∧ nrm k x ∈ (σ (prd (x k))).2)

theorem realize_eq (c : Bool) (k : Fin 4) (m : ℕ) (σ : Fin (2 * L) → Cell L) :
    realize c k σ = plusPart c k m σ ∪ minusPart c k m σ := by
  ext x
  simp only [realize, plusPart, minusPart, mem_filter, mem_univ, true_and, mem_union]
  tauto

omit [NeZero L] in
theorem mem_image_refl (k : Fin 4) (m : ℕ) (hm : m < L) (c : Bool)
    (S : Finset (FinBox 4 (2 * L))) (x : FinBox 4 (2 * L)) :
    x ∈ S.image (reflSite k m hm c) ↔ reflSite k m hm c x ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    rwa [reflSite_invol]
  · intro h
    exact mem_image.mpr ⟨_, h, reflSite_invol k m hm c x⟩

theorem nrm_refl (k : Fin 4) (m : ℕ) (hm : m < L) (c : Bool) (x : FinBox 4 (2 * L)) :
    nrm k (reflSite k m hm c x) = nrm k x := by
  simp only [nrm, reflSite, Function.update_idem]

theorem realize_reflPlus (c : Bool) (k : Fin 4) (m : ℕ) (hm : m < L)
    (σ : Fin (2 * L) → Cell L) :
    realize c k (reflPlus (swapι c) m hm σ) =
      plusPart c k m σ ∪ (plusPart c k m σ).image (reflSite k m hm c) := by
  ext x
  have hpl := cellRefl_plus m hm (x k)
  have hpl' := cellRefl_plus m hm (prd (x k))
  simp only [mem_union, mem_image_refl]
  simp only [realize, plusPart, mem_filter, mem_univ, true_and, nrm_refl, reflSite_self,
    reflPlus]
  cases c
  · simp only [coordRefl, Bool.false_eq_true, if_false, prd_siteRefl, true_and, swapι]
    rw [siteRefl_eq, hpl, hpl']
    by_cases h1 : inPlus L m (x k) <;> by_cases h2 : inPlus L m (prd (x k)) <;>
      simp only [h1, h2, if_true, if_false, Prod.fst_swap, Prod.snd_swap, true_and, false_and,
        not_true, not_false_iff, or_false, false_or] <;> tauto
  · simp only [coordRefl, if_true, swapι, id, hpl, Bool.true_eq_false, false_and, or_false]
    by_cases h1 : inPlus L m (x k) <;>
      simp only [h1, if_true, if_false, true_and, false_and, not_true, not_false_iff,
        or_false, false_or]

theorem realize_reflMinus (c : Bool) (k : Fin 4) (m : ℕ) (hm : m < L)
    (σ : Fin (2 * L) → Cell L) :
    realize c k (reflMinus (swapι c) m hm σ) =
      minusPart c k m σ ∪ (minusPart c k m σ).image (reflSite k m hm c) := by
  ext x
  have hpl := cellRefl_plus m hm (x k)
  have hpl' := cellRefl_plus m hm (prd (x k))
  simp only [mem_union, mem_image_refl]
  simp only [realize, minusPart, mem_filter, mem_univ, true_and, nrm_refl, reflSite_self,
    reflMinus]
  cases c
  · simp only [coordRefl, Bool.false_eq_true, if_false, prd_siteRefl, true_and, swapι]
    rw [siteRefl_eq, hpl, hpl']
    by_cases h1 : inPlus L m (x k) <;> by_cases h2 : inPlus L m (prd (x k)) <;>
      simp only [h1, h2, if_true, if_false, Prod.fst_swap, Prod.snd_swap, true_and, false_and,
        not_true, not_false_iff, or_false, false_or] <;> tauto
  · simp only [coordRefl, if_true, swapι, id, hpl, Bool.true_eq_false, false_and, or_false]
    by_cases h1 : inPlus L m (x k) <;>
      simp only [h1, if_true, if_false, true_and, false_and, not_true, not_false_iff,
        or_false, false_or]


theorem plusPart_closed (π : BlockMono.Plane 4) (k : Fin 4) (m : ℕ) (hm : m < L)
    (σ : Fin (2 * L) → Cell L) :
    ∀ x ∈ plusPart (cellDir π k) k m σ, SitePlus π k m x := by
  intro x hx
  have ht := (x k).isLt
  have hp := prd_val (x k)
  simp only [plusPart, mem_filter, mem_univ, true_and] at hx
  unfold SitePlus
  cases hc : cellDir π k
  · rw [hc] at hx
    simp only [Bool.false_eq_true, if_false]
    rcases hx with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact ⟨h.1, h.2.le⟩
    · have h1 := h.1
      have h2 := h.2
      split_ifs at hp <;> omega
  · rw [hc] at hx
    simp only [if_true]
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (by simp)

theorem minusPart_closed (π : BlockMono.Plane 4) (k : Fin 4) (m : ℕ) (hm : m < L)
    (σ : Fin (2 * L) → Cell L) :
    ∀ x ∈ (minusPart (cellDir π k) k m σ).image (reflSite k m hm (cellDir π k)),
      SitePlus π k m x := by
  intro x hx
  have ht := (x k).isLt
  have hp := prd_val (x k)
  have hpl := cellRefl_plus m hm (x k)
  have hpl' := cellRefl_plus m hm (prd (x k))
  rw [mem_image_refl] at hx
  simp only [minusPart, mem_filter, mem_univ, true_and, reflSite_self] at hx
  unfold SitePlus
  cases hc : cellDir π k
  · rw [hc] at hx
    simp only [coordRefl, Bool.false_eq_true, if_false, prd_siteRefl] at hx
    rw [siteRefl_eq, hpl, hpl'] at hx
    simp only [Bool.false_eq_true, if_false]
    rcases hx with ⟨h, -⟩ | ⟨-, h, -⟩
    · have h' := not_not.mp h
      have h1 := h'.1
      have h2 := h'.2
      split_ifs at hp <;> omega
    · have h' := not_not.mp h
      exact ⟨h'.1, h'.2.le⟩
  · rw [hc] at hx
    simp only [coordRefl, if_true, hpl] at hx
    simp only [if_true]
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact not_not.mp h
    · exact absurd h (by simp)

/-- Reflection Cauchy–Schwarz at the level of patterns. -/
theorem pattern_cs (β δ : ℝ) (π : BlockMono.Plane 4) (k : Fin 4) (m : ℕ) (hm : m < L)
    (σ : Fin (2 * L) → Cell L) :
    planeProb n β δ π (realize (cellDir π k) k σ) ^ 2 ≤
      planeProb n β δ π (realize (cellDir π k) k (reflPlus (swapι (cellDir π k)) m hm σ)) *
      planeProb n β δ π (realize (cellDir π k) k (reflMinus (swapι (cellDir π k)) m hm σ)) := by
  rw [realize_eq (cellDir π k) k m σ, realize_reflPlus, realize_reflMinus]
  have h := site_cs (n := n) β δ π k m hm (plusPart (cellDir π k) k m σ)
    ((minusPart (cellDir π k) k m σ).image (reflSite k m hm (cellDir π k)))
    (plusPart_closed π k m hm σ) (minusPart_closed π k m hm σ)
  have him : ((minusPart (cellDir π k) k m σ).image (reflSite k m hm (cellDir π k))).image
      (reflSite k m hm (cellDir π k)) = minusPart (cellDir π k) k m σ := by
    ext x
    rw [mem_image_refl, mem_image_refl, reflSite_invol]
  rw [him, union_comm ((minusPart (cellDir π k) k m σ).image _)] at h
  exact h

/-- The pattern recording the layers of a family of sites as bottoms of cells. -/
def sliceCell (k : Fin 4) (S : Finset (FinBox 4 (2 * L))) (t : Fin (2 * L)) : Cell L :=
  ((S.filter fun x => x k = t).image (nrm k), ∅)

/-- Dissemination of layer `t` of `S` in direction `k`: to all layers in a
direction spanned by the plane, to the layers of the same parity otherwise. -/
def spread (c : Bool) (k : Fin 4) (t : Fin (2 * L)) (S : Finset (FinBox 4 (2 * L))) :
    Finset (FinBox 4 (2 * L)) :=
  univ.filter fun x => Function.update x k t ∈ S ∧ (c = true ∨ (x k).val % 2 = t.val % 2)

theorem mem_slice (k : Fin 4) (S : Finset (FinBox 4 (2 * L))) (t : Fin (2 * L))
    (x : FinBox 4 (2 * L)) :
    nrm k x ∈ (S.filter fun y => y k = t).image (nrm k) ↔ Function.update x k t ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := mem_image.mp h
    obtain ⟨hyS, hyk⟩ := mem_filter.mp hy
    have : Function.update x k t = y := by
      funext l
      by_cases hl : l = k
      · subst hl; rw [Function.update_self, hyk]
      · have := congrFun he l
        simp only [nrm, Function.update_of_ne hl] at this
        rw [Function.update_of_ne hl, this]
    rwa [this]
  · intro h
    refine mem_image.mpr ⟨_, mem_filter.mpr ⟨h, Function.update_self ..⟩, ?_⟩
    simp only [nrm, Function.update_idem]

theorem realize_slice (c : Bool) (k : Fin 4) (S : Finset (FinBox 4 (2 * L))) :
    realize c k (sliceCell k S) = S := by
  ext x
  simp only [realize, sliceCell, mem_filter, mem_univ, true_and, mem_slice, notMem_empty,
    and_false, or_false, Function.update_eq_self]

theorem realize_diss (c : Bool) (k : Fin 4) (S : Finset (FinBox 4 (2 * L))) (t : Fin (2 * L)) :
    realize c k (diss (swapι c) t (sliceCell k S t)) = spread c k t S := by
  ext x
  have ht := (x k).isLt
  have hp := prd_val (x k)
  simp only [realize, spread, diss, mem_filter, mem_univ, true_and]
  cases c
  · have hpar : ((prd (x k)).val + t.val) % 2 = 0 ↔ ¬ ((x k).val + t.val) % 2 = 0 := by
      split_ifs at hp <;> omega
    have hpar' : (x k).val % 2 = t.val % 2 ↔ ((x k).val + t.val) % 2 = 0 := by omega
    by_cases h : ((x k).val + t.val) % 2 = 0
    · have h' : ¬ ((prd (x k)).val + t.val) % 2 = 0 := fun h' => hpar.mp h' h
      simp only [h, h', if_true, if_false, swapι, Bool.false_eq_true, sliceCell,
        Prod.snd_swap, mem_slice, true_and, or_self, hpar'.mpr h, false_or, and_true]
    · have h' : ((prd (x k)).val + t.val) % 2 = 0 := hpar.mpr h
      have hne : ¬ (x k).val % 2 = t.val % 2 := fun h'' => h (hpar'.mp h'')
      simp only [h, h', if_true, if_false, swapι, Bool.false_eq_true, sliceCell, Prod.fst_swap,
        notMem_empty, or_self, hne, and_false]
  · simp only [swapι, if_true, id, ite_self, sliceCell, mem_slice, Bool.true_eq_false,
      false_and, or_false, true_or, and_true]

/-- **One-directional chessboard estimate** for plaquettes of one plane. -/
theorem chess_dir (β δ : ℝ) (π : BlockMono.Plane 4) (k : Fin 4)
    (S : Finset (FinBox 4 (2 * L))) :
    planeProb n β δ π S ≤
      ∏ t, planeProb n β δ π (spread (cellDir π k) k t S) ^ (((2 * L : ℕ) : ℝ)⁻¹) := by
  have h := chessboard (NeZero.pos L) (swapι_invol (L := L) (cellDir π k))
    (fun σ => planeProb n β δ π (realize (cellDir π k) k σ))
    (fun σ => planeProb_nonneg β δ π _) (fun m hm σ => pattern_cs β δ π k m hm σ)
    (sliceCell k S)
  simp only [realize_slice, realize_diss] at h
  exact h

theorem chess_step (β δ : ℝ) (π : BlockMono.Plane 4) (k : Fin 4)
    (ψ : FinBox 4 (2 * L) → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (S R : Finset (FinBox 4 (2 * L))) (e : ℝ)
    (h : ∀ t, planeProb n β δ π (spread (cellDir π k) k t S) ≤
      ∏ x ∈ R.filter (fun x => x k = t), ψ x ^ e) :
    planeProb n β δ π S ≤ ∏ x ∈ R, ψ x ^ (e * ((2 * L : ℕ) : ℝ)⁻¹) := by
  refine (chess_dir β δ π k S).trans ?_
  calc ∏ t, planeProb n β δ π (spread (cellDir π k) k t S) ^ (((2 * L : ℕ) : ℝ)⁻¹)
      ≤ ∏ t, (∏ x ∈ R.filter (fun x => x k = t), ψ x ^ e) ^ (((2 * L : ℕ) : ℝ)⁻¹) :=
        prod_le_prod (fun t _ => Real.rpow_nonneg (planeProb_nonneg β δ π _) _)
          (fun t _ => Real.rpow_le_rpow (planeProb_nonneg β δ π _) (h t) (by positivity))
    _ = ∏ t, ∏ x ∈ R.filter (fun x => x k = t), ψ x ^ (e * ((2 * L : ℕ) : ℝ)⁻¹) := by
        refine prod_congr rfl fun t _ => ?_
        rw [← Real.finset_prod_rpow _ _ (fun x _ => Real.rpow_nonneg (hψ x) e)]
        exact prod_congr rfl fun x _ => (Real.rpow_mul (hψ x) _ _).symm
    _ = ∏ x ∈ R, ψ x ^ (e * ((2 * L : ℕ) : ℝ)⁻¹) :=
        prod_fiberwise R (fun x => x k) _

/-- The parity class of a site relative to a plane: the two coordinates
orthogonal to the plane keep their parity. It has `4 * L ^ 4` elements. -/
def parityClass (π : BlockMono.Plane 4) (τ : FinBox 4 (2 * L)) : Finset (FinBox 4 (2 * L)) :=
  univ.filter fun x => ∀ k, cellDir π k = true ∨ (x k).val % 2 = (τ k).val % 2

omit [NeZero L] in
private theorem spread_four (π : BlockMono.Plane 4) (S : Finset (FinBox 4 (2 * L)))
    (t0 t1 t2 t3 : Fin (2 * L)) :
    spread (cellDir π 3) 3 t3 (spread (cellDir π 2) 2 t2 (spread (cellDir π 1) 1 t1
      (spread (cellDir π 0) 0 t0 S))) =
      if ![t0, t1, t2, t3] ∈ S then parityClass π ![t0, t1, t2, t3] else ∅ := by
  ext x
  have hupd : Function.update (Function.update (Function.update (Function.update x 3 t3) 2 t2)
      1 t1) 0 t0 = ![t0, t1, t2, t3] := by
    funext l
    fin_cases l <;> simp [Function.update]
  have h0 : (Function.update (Function.update (Function.update x 3 t3) 2 t2) 1 t1) 0 = x 0 := by
    simp [Function.update]
  have h1 : (Function.update (Function.update x 3 t3) 2 t2) 1 = x 1 := by
    simp [Function.update]
  have h2 : (Function.update x 3 t3) 2 = x 2 := by
    simp [Function.update]
  simp only [spread, mem_filter, mem_univ, true_and, hupd, h0, h1, h2]
  by_cases hS : ![t0, t1, t2, t3] ∈ S
  · simp only [hS, if_true, true_and, parityClass, mem_filter, mem_univ]
    constructor
    · rintro ⟨⟨⟨p0, p1⟩, p2⟩, p3⟩
      intro k
      fin_cases k
      exacts [p0, p1, p2, p3]
    · intro h
      exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
  · simp only [hS, if_false, false_and, notMem_empty]

omit [NeZero L] in
private theorem filter_four (S : Finset (FinBox 4 (2 * L))) (t0 t1 t2 t3 : Fin (2 * L)) :
    (((S.filter fun x => x 0 = t0).filter fun x => x 1 = t1).filter fun x => x 2 = t2).filter
      (fun x => x 3 = t3) = if ![t0, t1, t2, t3] ∈ S then {![t0, t1, t2, t3]} else ∅ := by
  ext x
  have hx : (x 0 = t0 ∧ x 1 = t1 ∧ x 2 = t2 ∧ x 3 = t3) ↔ x = ![t0, t1, t2, t3] := by
    constructor
    · rintro ⟨a, b, c, d⟩
      funext l
      fin_cases l <;> simp [a, b, c, d]
    · rintro rfl
      simp
  simp only [mem_filter]
  by_cases hS : ![t0, t1, t2, t3] ∈ S
  · rw [if_pos hS, mem_singleton, ← hx]
    constructor
    · rintro ⟨⟨⟨⟨-, a⟩, b⟩, c⟩, d⟩
      exact ⟨a, b, c, d⟩
    · intro h
      have := hx.mp h
      subst this
      exact ⟨⟨⟨⟨hS, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩
  · rw [if_neg hS]
    simp only [notMem_empty, iff_false]
    rintro ⟨⟨⟨⟨hxS, a⟩, b⟩, c⟩, d⟩
    exact hS (hx.mp ⟨a, b, c, d⟩ ▸ hxS)

/-- **Chessboard estimate** for the plaquettes of one coordinate plane on the
periodic lattice of side `2 * L`, for every real `β`. -/
theorem chessboard_plane (β δ : ℝ) (π : BlockMono.Plane 4) (S : Finset (FinBox 4 (2 * L))) :
    planeProb n β δ π S ≤
      ∏ x ∈ S, planeProb n β δ π (parityClass π x) ^ ((((2 * L : ℕ) : ℝ) ^ 4)⁻¹) := by
  let ψ : FinBox 4 (2 * L) → ℝ := fun x => planeProb n β δ π (parityClass π x)
  have hψ : ∀ x, 0 ≤ ψ x := fun x => planeProb_nonneg β δ π _
  have h4 : ∀ t0 t1 t2 t3, planeProb n β δ π (spread (cellDir π 3) 3 t3
      (spread (cellDir π 2) 2 t2 (spread (cellDir π 1) 1 t1 (spread (cellDir π 0) 0 t0 S)))) ≤
      ∏ x ∈ (((S.filter fun x => x 0 = t0).filter fun x => x 1 = t1).filter
        fun x => x 2 = t2).filter (fun x => x 3 = t3), ψ x ^ (1 : ℝ) := by
    intro t0 t1 t2 t3
    rw [spread_four, filter_four]
    by_cases hS : ![t0, t1, t2, t3] ∈ S
    · rw [if_pos hS, if_pos hS, prod_singleton, Real.rpow_one]
    · rw [if_neg hS, if_neg hS, prod_empty, planeProb_empty]
  have h3 := fun t0 t1 t2 => chess_step β δ π 3 ψ hψ _ _ 1 (h4 t0 t1 t2)
  have h2 := fun t0 t1 => chess_step β δ π 2 ψ hψ _ _ _ (h3 t0 t1)
  have h1 := fun t0 => chess_step β δ π 1 ψ hψ _ _ _ (h2 t0)
  have h0 := chess_step β δ π 0 ψ hψ _ _ _ h1
  have he : (1 : ℝ) * ((2 * L : ℕ) : ℝ)⁻¹ * ((2 * L : ℕ) : ℝ)⁻¹ * ((2 * L : ℕ) : ℝ)⁻¹ *
      ((2 * L : ℕ) : ℝ)⁻¹ = ((((2 * L : ℕ) : ℝ) ^ 4)⁻¹) := by
    rw [← inv_pow]; ring
  rw [he] at h0
  exact h0


/-! ### Parity classes and the Peierls bound -/

omit [NeZero L] in
theorem card_parity (r : ℕ) (hr : r < 2) :
    (univ.filter fun a : Fin (2 * L) => a.val % 2 = r).card = L := by
  have h : (univ.filter fun a : Fin (2 * L) => a.val % 2 = r) =
      univ.image (fun u : Fin L => (⟨2 * u.val + r, by have := u.isLt; omega⟩ : Fin (2 * L))) := by
    ext a
    have ha := a.isLt
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      exact ⟨⟨a.val / 2, by omega⟩, Fin.ext (by change 2 * (a.val / 2) + r = a.val; omega)⟩
    · rintro ⟨u, rfl⟩
      change (2 * u.val + r) % 2 = r
      omega
  rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
  intro u v huv
  have := congrArg Fin.val huv
  change 2 * u.val + r = 2 * v.val + r at this
  exact Fin.ext (by omega)

theorem prod_cellDir (π : BlockMono.Plane 4) (a b : ℕ) :
    ∏ k : Fin 4, (if cellDir π k = true then a else b) = a ^ 2 * b ^ 2 := by
  rcases π with ⟨⟨i, j⟩, h⟩
  fin_cases i <;> fin_cases j <;> simp [cellDir, Fin.prod_univ_four] at h ⊢ <;> ring

omit [NeZero L] in
theorem card_parityClass (π : BlockMono.Plane 4) (τ : FinBox 4 (2 * L)) :
    (parityClass π τ).card = 4 * L ^ 4 := by
  have h : parityClass π τ = Fintype.piFinset (fun k : Fin 4 =>
      if cellDir π k = true then (univ : Finset (Fin (2 * L)))
      else univ.filter fun a : Fin (2 * L) => a.val % 2 = (τ k).val % 2) := by
    ext x
    simp only [parityClass, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    by_cases hc : cellDir π k = true
    · simp [hc]
    · simp [hc]
  rw [h, Fintype.card_piFinset]
  have hk (k : Fin 4) : (if cellDir π k = true then (univ : Finset (Fin (2 * L)))
      else univ.filter fun a : Fin (2 * L) => a.val % 2 = (τ k).val % 2).card =
      if cellDir π k = true then 2 * L else L := by
    split_ifs
    · rw [card_univ, Fintype.card_fin]
    · exact card_parity _ (Nat.mod_lt _ (by norm_num))
  simp_rw [hk]
  rw [prod_cellDir]
  ring

omit [NeZero L] in
theorem card_siteFaces (π : BlockMono.Plane 4) (S : Finset (FinBox 4 (2 * L))) :
    (siteFaces π S).card = S.card :=
  card_image_of_injective _ fun _ _ h => congrArg ConcretePlaquette.site h

theorem planeProb_parityClass_le {δ β : ℝ} (hd : 0 < δ) (hb : 0 ≤ β)
    (ht : threshold (2 * L) n (4 * L ^ 4) δ ≤ β) (π : BlockMono.Plane 4)
    (τ : FinBox 4 (2 * L)) :
    planeProb n β δ π (parityClass π τ) ≤ penalty n (4 * L ^ 4) β δ := by
  have hc : (siteFaces π (parityClass π τ)).card = 4 * L ^ 4 := by
    rw [card_siteFaces, card_parityClass]
  have hne : (siteFaces π (parityClass π τ)).Nonempty := by
    apply card_pos.mp
    rw [hc]
    have := NeZero.pos L
    positivity
  have h := peierls_faces (n := n) (siteFaces π (parityClass π τ)) hne hd hb (by rwa [hc])
  rwa [hc] at h

/-- **Volume-uniform Peierls bound in one plane**, with no chessboard hypothesis. -/
theorem uniform_peierls_plane {δ β : ℝ} (hd : 0 < δ) (hb : 0 ≤ β)
    (ht : threshold (2 * L) n (4 * L ^ 4) δ ≤ β) (π : BlockMono.Plane 4)
    (S : Finset (FinBox 4 (2 * L))) :
    planeProb n β δ π S ≤ Real.exp (-β * δ ^ 2 * S.card / (32 * n)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine (chessboard_plane β δ π S).trans ?_
  have hq (x : FinBox 4 (2 * L)) :
      planeProb n β δ π (parityClass π x) ^ ((((2 * L : ℕ) : ℝ) ^ 4)⁻¹) ≤
        Real.exp (-β * δ ^ 2 / (32 * n)) := by
    refine (Real.rpow_le_rpow (planeProb_nonneg β δ π _)
      (planeProb_parityClass_le hd hb ht π x) (by positivity)).trans_eq ?_
    rw [penalty, ← Real.exp_mul]
    congr 1
    push_cast
    field_simp
    ring
  refine (prod_le_prod (fun x _ => Real.rpow_nonneg (planeProb_nonneg β δ π _) _)
    (fun x _ => hq x)).trans_eq ?_
  rw [prod_const, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem radius_parity_le {δ : ℝ} (hd : 0 < δ) :
    δ / Real.sqrt 776 ≤ comparisonRadius (2 * L) (4 * L ^ 4) δ := by
  have hv : (1 : ℝ) ≤ (L : ℝ) ^ 4 := by
    exact_mod_cast (show 0 < L ^ 4 from pow_pos (NeZero.pos L) _)
  have h1 : δ / Real.sqrt 776 = Real.sqrt (δ ^ 2 / 776) := by
    rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hd.le]
  rw [h1, comparisonRadius, faces, card_plaquettes]
  apply Real.sqrt_le_sqrt
  push_cast
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg δ), sq_nonneg δ]

omit [NeZero n] in
theorem threshold_parity_le {δ : ℝ} (hd : 0 < δ) :
    threshold (2 * L) n (4 * L ^ 4) δ ≤ 128 * n / δ ^ 2 * entropy n (δ / Real.sqrt 776) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have he := entropy_antitone n (by positivity) (radius_parity_le (L := L) hd)
  refine le_trans (b := 128 * n / δ ^ 2 * entropy n (comparisonRadius (2 * L) (4 * L ^ 4) δ)) ?_
    (mul_le_mul_of_nonneg_left he (by positivity))
  rw [threshold, bonds, card_posEdges]
  apply le_of_eq
  push_cast
  field_simp
  ring

/-- The volume-independent threshold of the unconditional estimates. -/
def parityThreshold (n : ℕ) (δ : ℝ) : ℝ :=
  max (128 * n / δ ^ 2 * entropy n (δ / Real.sqrt 776)) (384 * n * Real.log 96 / δ ^ 2)

omit [NeZero L] in
theorem eq_siteFaces {π : BlockMono.Plane 4} {T : Finset (ConcretePlaquette 4 (2 * L))}
    (hT : T ⊆ planeFaces (2 * L) π) : T = siteFaces π (T.image fun p => p.site) := by
  ext p
  simp only [siteFaces, mem_image, exists_exists_and_eq_and]
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := (mem_filter.mp (hT hp)).2
    refine ⟨p, hp, ?_⟩
    rcases p with ⟨x, i, j, h⟩
    dsimp only at h1 h2
    subst h1 h2
    rfl
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_filter.mp (hT hq)).2
    rcases q with ⟨x, i, j, h⟩
    dsimp only at h1 h2
    subst h1 h2
    exact hq

/-- **Unconditional volume-uniform Peierls bound** for an arbitrary family of
plaquettes on the lattice of side `2 * L`: the threshold does not depend on `L`. -/
theorem uniform_peierls_faces {δ β : ℝ} (hd : 0 < δ) (hb : 0 ≤ β)
    (hβ : 128 * n / δ ^ 2 * entropy n (δ / Real.sqrt 776) ≤ β)
    (S : Finset (ConcretePlaquette 4 (2 * L))) :
    (gibbs (2 * L) n β).real (bad n δ S) ≤ Real.exp (-β * δ ^ 2 * S.card / (192 * n)) := by
  obtain ⟨π, T, hT, hπ, hc⟩ := largest_plane S
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsub : bad n δ S ⊆ bad n δ T := fun _ h p hpt => h p (hT hpt)
  have hTe := eq_siteFaces hπ
  have hcard : (T.image fun p => p.site).card = T.card := by
    conv_rhs => rw [hTe, card_siteFaces]
  have h := uniform_peierls_plane (n := n) hd hb ((threshold_parity_le hd).trans hβ) π
    (T.image fun p => p.site)
  rw [planeProb, ← hTe, hcard] at h
  refine (measureReal_mono hsub).trans (h.trans (Real.exp_le_exp.mpr ?_))
  have hc' : (S.card : ℝ) ≤ 6 * T.card := by exact_mod_cast hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hc' (mul_nonneg hb (sq_nonneg δ)), hn,
    mul_nonneg (mul_nonneg hb (sq_nonneg δ)) hn.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (mul_nonneg hb (sq_nonneg δ))) hn.le]

private theorem absorb_choices' {δ β : ℝ} (hd : 0 < δ)
    (hβ : 384 * n * Real.log 96 / δ ^ 2 ≤ β) (m : ℕ) :
    (96 : ℝ) ^ m * Real.exp (-β * δ ^ 2 * m / (192 * n)) ≤
      Real.exp (-β * δ ^ 2 * m / (384 * n)) := by
  have he : (96 : ℝ) ^ m = Real.exp (m * Real.log 96) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 96)]
  rw [he, ← Real.exp_add, Real.exp_le_exp]
  rw [div_le_iff₀ (by positivity)] at hβ
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) m)]

/-- **Unconditional volume-uniform Peierls bound for bad blocks.** -/
theorem uniform_peierls {δ β : ℝ} (hd : 0 < δ) (hb : 0 ≤ β) (hβ : parityThreshold n δ ≤ β)
    (B : Finset (FinBox 4 L)) :
    (gibbs (2 * L) n β).real (contains n δ B) ≤
      Real.exp (-β * δ ^ 2 * B.card / (384 * n)) := by
  obtain ⟨ht, ha⟩ := max_le_iff.mp hβ
  refine (measureReal_mono (contains_subset B n δ)).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  have h (f : Selection B) : (gibbs (2 * L) n β).real (bad n δ (selected B f)) ≤
      Real.exp (-β * δ ^ 2 * B.card / (192 * n)) := by
    simpa only [card_selected] using uniform_peierls_faces hd hb ht (selected B f)
  refine (sum_le_sum (s := univ) (fun f _ => h f)).trans ?_
  rw [sum_const, card_univ, card_selections, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact absorb_choices' hd ha _

/-- **Unconditional intensive bound on the mean number of bad blocks.** -/
theorem expected_blocks_le_uniform {δ β : ℝ} (hd : 0 < δ) (hb : 0 ≤ β)
    (hβ : parityThreshold n δ ≤ β) :
    ∫ A, ((blocks A δ).card : ℝ) ∂(gibbs (2 * L) n β)
      ≤ (L : ℝ) ^ 4 * Real.exp (-β * δ ^ 2 / (384 * n)) := by
  rw [integral_blockCount]
  have h (y : FinBox 4 L) : (gibbs (2 * L) n β).real (contains n δ {y}) ≤
      Real.exp (-β * δ ^ 2 / (384 * n)) := by
    simpa using uniform_peierls (n := n) hd hb hβ {y}
  refine (sum_le_sum (fun y _ => h y)).trans_eq ?_
  rw [sum_const, card_univ, card_sites, nsmul_eq_mul, Nat.cast_pow]

/-- **Unconditional intensive cube-shadow bound** at one blocking step: the
threshold `parityThreshold n δ` does not depend on the volume and no chessboard
hypothesis is carried. -/
theorem intensive_cubeShadow (hn : 2 ≤ n) {δ β : ℝ}
    (hd : 0 < δ) (hb : 0 ≤ β) (hβ : parityThreshold n δ ≤ β) :
    (∫ V, (totalEqCost n V - 8 * BlockMono.totalWilsonCost n V)
        ∂(effectiveMeasure L (gibbs (2 * L) n β))) / (L : ℝ) ^ 4
      ≤ (32 / 3) * Real.sqrt (Sun.beta (n : ℝ)) * δ *
          ((∫ V, BlockMono.totalWilsonCost n V ∂(effectiveMeasure L (gibbs (2 * L) n β))) /
            (L : ℝ) ^ 4) + 16 * cubeExcessCeiling n * Real.exp (-β * δ ^ 2 / (384 * n)) := by
  have h := effectiveMeasure_cubeShadow_of_count hn hd.le _ (expected_blocks_le_uniform (L := L) hd hb hβ)
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [div_le_iff₀ (by positivity), add_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ (by positivity)]
  exact h.trans_eq (by ring)

end YangMills.RG.BalabanCubeBridge

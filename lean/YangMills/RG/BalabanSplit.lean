import YangMills.RG.BalabanCurvature
import YangMills.RG.BalabanPeierls

/-!
# An exact small-field / large-field partition of the Wilson law

Assign every oriented positive face to the unique block containing its
basepoint. This includes faces crossing block boundaries. A bad block
therefore supplies at least one distinct large plaquette. On every
remaining block the same axial gauge and the same chart bounds work.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette GaugeConfig Finset MeasureTheory
variable {L n m : ℕ} [NeZero L] [NeZero n] {δ β : ℝ}

def Good (A : Config 4 (2*L) n) (δ : ℝ) (y : FinBox 4 L) : Prop :=
  ∀ p : ConcretePlaquette 4 (2*L), base p.site = y → radius (plaquetteHolonomy A p) ≤ δ

omit [NeZero n] in
theorem Good.small {A : Config 4 (2*L) n} {y : FinBox 4 L} (h : Good A δ y) :
    Small A δ y := fun p hp => h p hp.1

def largeFaces (A : Config 4 (2*L) n) (δ : ℝ) :=
  univ.filter (fun p : ConcretePlaquette 4 (2*L) => δ < radius (plaquetteHolonomy A p))

def blocks (A : Config 4 (2*L) n) (δ : ℝ) :=
  (largeFaces A δ).image (fun p => base p.site)

def sector (n : ℕ) (δ : ℝ) (B : Finset (FinBox 4 L)) : Set (Config 4 (2*L) n) :=
  {A | blocks A δ = B}

def contains (n : ℕ) (δ : ℝ) (B : Finset (FinBox 4 L)) : Set (Config 4 (2*L) n) :=
  {A | B ⊆ blocks A δ}

omit [NeZero n] in
theorem mem_blocks (A : Config 4 (2*L) n) (y : FinBox 4 L) :
    y ∈ blocks A δ ↔ ¬Good A δ y := by
  simp only [blocks, largeFaces, mem_image, mem_filter, mem_univ, true_and, Good]
  push Not
  exact exists_congr fun _ => and_comm

omit [NeZero n] in
theorem sector_empty : sector (L:=L) n δ ∅ = region (2*L) n δ := by
  ext A
  change blocks A δ = ∅ ↔ ∀ p : ConcretePlaquette 4 (2*L), radius (plaquetteHolonomy A p) ≤ δ
  rw [← not_nonempty_iff_eq_empty]
  constructor
  · intro h p
    have hg : Good A δ (base p.site) := by
      by_contra hn
      exact h ⟨_,(mem_blocks _ _).mpr hn⟩
    exact hg p rfl
  · rintro h ⟨y,hy⟩
    exact (mem_blocks _ _).mp hy (fun p _ => h p)

theorem measurable_block (y : FinBox 4 L) :
    MeasurableSet {A : Config 4 (2*L) n | y ∈ blocks A δ} := by
  simp_rw [mem_blocks, Good]
  apply MeasurableSet.compl
  change MeasurableSet {A : Config 4 (2*L) n | ∀ p : ConcretePlaquette 4 (2*L),
    base p.site = y → radius (plaquetteHolonomy A p) ≤ δ}
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun p => ?_
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le
    (radius_cont.measurable.comp (measurable_plaquetteHolonomy p)) measurable_const

theorem measurable_sector (B : Finset (FinBox 4 L)) :
    MeasurableSet (sector n δ B) := by
  simp only [sector, Finset.ext_iff, Set.setOf_forall]
  exact MeasurableSet.iInter fun y => (measurable_block y).iff (by by_cases h : y ∈ B <;> simp [h])

theorem measurable_contains (B : Finset (FinBox 4 L)) :
    MeasurableSet (contains n δ B) := by
  have he : contains n δ B = ⋂ y ∈ B, {A : Config 4 (2*L) n | y ∈ blocks A δ} := by
    ext A
    simp [contains, Finset.subset_iff]
  rw [he]
  exact MeasurableSet.biInter B.countable_toSet fun y _ => measurable_block y

/-- Exact probability decomposition on any measurable test event. -/
theorem split_law (β δ : ℝ) {D : Set (Config 4 (2*L) n)} (hD : MeasurableSet D) :
    (gibbs (2*L) n β).real D =
      ∑ B : Finset (FinBox 4 L), (gibbs (2*L) n β).real (D ∩ sector n δ B) := by
  have he : D = ⋃ B, D ∩ sector n δ B := by ext A; simp [sector]
  conv_lhs => rw [he]
  refine measureReal_iUnion_fintype (fun B C hBC => Set.disjoint_left.mpr ?_)
    (fun B => hD.inter (measurable_sector B))
  exact fun _ h h' => hBC (h.2.symm.trans h'.2)

omit [NeZero n] in
theorem count_faces {A : Config 4 (2*L) n} (h : m ≤ (blocks A δ).card) :
    A ∈ many n δ m := by
  refine Set.mem_iUnion.mpr ⟨largeFaces A δ, Set.mem_iUnion.mpr ⟨h.trans card_image_le, ?_⟩⟩
  exact fun _ hp => (mem_filter.mp hp).2.le

/-- Even allowing all choices of the m locations at once. -/
theorem peierls_count (hm : 0 < m) (hd : 0 < δ) (hb : 0 ≤ β)
    (ht : threshold (2*L) n m δ ≤ β) :
    (gibbs (2*L) n β).real {A | m ≤ (blocks A δ).card} ≤ penalty n m β δ :=
  le_trans (measureReal_mono (fun _ ha => count_faces ha)) (peierls_many hm hd hb ht)

/-- Every specified block is large. Other blocks are unrestricted. -/
theorem peierls_blocks (B : Finset (FinBox 4 L)) (hne : B.Nonempty)
    (hd : 0 < δ) (hb : 0 ≤ β) (ht : threshold (2*L) n B.card δ ≤ β) :
    (gibbs (2*L) n β).real (contains n δ B) ≤
      Real.exp (-β * δ^2 * B.card / (8*n)) := by
  refine le_trans (measureReal_mono ?_) (peierls_count hne.card_pos hd hb ht)
  exact fun _ ha => card_le_card ha

theorem peierls_sector (B : Finset (FinBox 4 L)) (hne : B.Nonempty)
    (hd : 0 < δ) (hb : 0 ≤ β) (ht : threshold (2*L) n B.card δ ≤ β) :
    (gibbs (2*L) n β).real (sector n δ B) ≤ penalty n B.card β δ :=
  le_trans (measureReal_mono (fun _ ha => subset_of_eq (Eq.symm ha)))
    (peierls_blocks B hne hd hb ht)

/-- One common representative and exact coarse field throughout each sector. -/
theorem sector_control {A : Config 4 (2*L) n} {B : Finset (FinBox 4 L)}
    (ha : A ∈ sector n δ B) (hd : 0 ≤ δ) (hc : 3*δ < 2) (hw : (n : ℝ)*(3*δ)^2 < 16) :
    blockMap L (fixed A) = blockMap L A ∧
    (∀ p : ConcretePlaquette 4 (2*L), base p.site ∉ B → Controlled (plaquetteHolonomy A p) δ) ∧
    ∀ y ∉ B, ∀ s i, i ∉ s → radius (link (fixed A) y s i) ≤ 3*δ ∧
      Controlled (link (fixed A) y s i) (3*δ) := by
  have h (y : FinBox 4 L) (hy : y ∉ B) : Good A δ y := by
    change blocks A δ = B at ha
    rw [← ha, mem_blocks, not_not] at hy
    exact hy
  exact ⟨block_fixed A, fun p hp => controlled _ (h _ hp p rfl) (by linarith)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd (by linarith : δ ≤ 3*δ) 2) (by positivity)) hw),
    fun y hy => (small_block A y hd (h y hy).small hc hw).2.2⟩

end YangMills.RG.Balaban

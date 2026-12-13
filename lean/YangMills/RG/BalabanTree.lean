import YangMills.RG.WilsonBlockCost

/-!
# Simultaneous axial gauge on the doubled four-torus

The offsets in a block are subsets of the four axes. The parent of
every non-root vertex deletes its largest axis. The ordered products
from the even root give a single gauge on the entire fine torus.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette GaugeConfig Finset
variable {L n : ℕ}

abbrev Axes := Finset (Fin 4)

def corner (y : FinBox 4 L) (s : Axes) : FinBox 4 (2*L) :=
  fun i => ⟨2*(y i).val + if i ∈ s then 1 else 0, by have := (y i).isLt; split <;> omega⟩

def base (x : FinBox 4 (2*L)) : FinBox 4 L :=
  fun i => ⟨(x i).val / 2, by have := (x i).isLt; omega⟩

def offset (x : FinBox 4 (2*L)) : Axes :=
  univ.filter (fun i => (x i).val % 2 = 1)

theorem base_corner (y : FinBox 4 L) (s : Axes) : base (corner y s) = y := by
  funext i
  apply Fin.ext
  simp only [base, corner]
  split <;> omega

theorem offset_corner (y : FinBox 4 L) (s : Axes) : offset (corner y s) = s := by
  ext i
  simp only [offset, corner, mem_filter, mem_univ, true_and]
  by_cases hi : i ∈ s <;> simp [hi]

theorem corner_base (x : FinBox 4 (2*L)) : corner (base x) (offset x) = x := by
  funext i
  apply Fin.ext
  simp only [offset, base, corner, mem_filter, mem_univ, true_and]
  split <;> omega

theorem corner_empty (y : FinBox 4 L) : corner y ∅ = coarseSiteEmbed y := by
  funext i
  apply Fin.ext
  simp [corner, coarseSiteEmbed]

variable [NeZero L]

theorem corner_insert (y : FinBox 4 L) {s : Axes} {i : Fin 4} (hi : i ∉ s) :
    corner y (insert i s) = (corner y s).shift i := by
  funext j
  apply Fin.ext
  by_cases h : j = i
  · subst j
    have := (y i).isLt
    simp [corner, FinBox.shift, hi, Nat.mod_eq_of_lt (by omega : 2*(y i).val + 1 < 2*L)]
  · simp [corner, FinBox.shift, h]

def link (A : Config 4 (2*L) n) (y : FinBox 4 L) (s : Axes) (i : Fin 4) :=
  A (⟨corner y s, i, true⟩ : ConcreteEdge 4 (2*L))

/-- Each recursive call follows the unique parent towards the root. -/
def transport (A : Config 4 (2*L) n) (y : FinBox 4 L) (s : Axes) : SU n :=
  if h : s.Nonempty then
    transport A y (s.erase (s.max' h)) * link A y (s.erase (s.max' h)) (s.max' h)
  else 1
termination_by s.card
decreasing_by exact card_lt_card (erase_ssubset (max'_mem s h))

theorem transport_insert (A : Config 4 (2*L) n) (y : FinBox 4 L)
    {s : Axes} {i : Fin 4} (hi : ∀ j ∈ s, j < i) :
    transport A y (insert i s) = transport A y s * link A y s i := by
  have hn := insert_nonempty i s
  have hm : (insert i s).max' hn = i := by
    refine le_antisymm (max'_le _ hn i (fun j hj => ?_)) (le_max' _ _ (mem_insert_self _ _))
    rcases mem_insert.mp hj with rfl | hj
    · exact le_rfl
    · exact (hi j hj).le
  have hni : i ∉ s := fun h => (hi i h).false
  rw [transport, dif_pos hn, hm, erase_insert hni]

def axial (A : Config 4 (2*L) n) : GaugeTransform 4 (2*L) (SU n) :=
  fun x => transport A (base x) (offset x)

def fixed (A : Config 4 (2*L) n) := gaugeAct (axial A) A

theorem axial_corner (A : Config 4 (2*L) n) (y : FinBox 4 L) (s : Axes) :
    axial A (corner y s) = transport A y s := by rw [axial, base_corner, offset_corner]

theorem axial_root (A : Config 4 (2*L) n) (y : FinBox 4 L) :
    axial A (coarseSiteEmbed y) = 1 := by
  rw [← corner_empty, axial_corner, transport, dif_neg (Finset.not_nonempty_empty)]

theorem tree_edge (A : Config 4 (2*L) n) (y : FinBox 4 L)
    {s : Axes} {i : Fin 4} (hi : ∀ j ∈ s, j < i) :
    link (fixed A) y s i = 1 := by
  change axial A (corner y s) * link A y s i * (axial A ((corner y s).shift i))⁻¹ = 1
  rw [← corner_insert y (show i ∉ s from fun h => (hi i h).false),
    axial_corner, axial_corner, transport_insert A y hi, mul_inv_cancel]

/-- Every even site is fixed. This preserves the full blocked configuration. -/
theorem block_fixed (A : Config 4 (2*L) n) : blockMap L (fixed A) = blockMap L A := by
  rw [fixed, blockMap_gaugeAct]
  apply GaugeConfig.ext'
  intro e
  rw [gaugeAct_apply]
  simp [axial_root]

theorem fixed_sublinks (A : Config 4 (2*L) n) (y : FinBox 4 L) (i : Fin 4) :
    fixed A (fineEdgeA y i) = 1 ∧
    fixed A (fineEdgeB y i) = blockMap L A ⟨y,i,true⟩ := by
  have ha := tree_edge A y (s:=∅) (i:=i) (by simp)
  rw [link, corner_empty] at ha
  change fixed A (fineEdgeA y i) = 1 at ha
  exact ⟨ha, by rw [← block_fixed A, blockMap_apply_pos, ha, one_mul]⟩

end YangMills.RG.Balaban

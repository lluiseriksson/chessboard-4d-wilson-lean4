import YangMills.RG.BalabanHaar
import YangMills.RG.WilsonTowerPeierls

/-!
# Normalized four-dimensional Wilson tails with a numerical threshold

β multiplies the normalized action ∑(1 - Re tr / n), so the repository
bare parameter is -(β/n). The threshold pays for the whole partition
function and can grow with the volume for a sparse set of defects.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Plaquette GaugeConfig MeasureTheory
variable {L n m : ℕ} [NeZero L] [NeZero n] {δ β : ℝ}

abbrev gibbs (L n : ℕ) [NeZero L] [NeZero n] (β : ℝ) :=
  wilsonGibbsMeasure (d:=4) (N:=L) n (-(β/n))

def faces (L : ℕ) : ℝ := Fintype.card (ConcretePlaquette 4 L)
def bonds (L : ℕ) : ℝ := Fintype.card (PosEdge 4 L)

def comparisonRadius (L m : ℕ) (δ : ℝ) :=
  Real.sqrt (m*δ^2 / (32*(faces L + 1)))

def threshold (L n m : ℕ) (δ : ℝ) :=
  8*n*(bonds L * entropy n (comparisonRadius L m δ)) / (m*δ^2)

def penalty (n m : ℕ) (β δ : ℝ) := Real.exp (-β * δ^2 * m / (8*n))

omit [NeZero L] in
theorem comparison_budget (L : ℕ) (hm : 0 < m) (hd : 0 < δ) :
    0 < comparisonRadius L m δ ∧
    faces L * (8*comparisonRadius L m δ ^ 2) ≤ (m : ℝ)*δ^2/4 := by
  have hp : 0 ≤ faces L := Nat.cast_nonneg _
  unfold comparisonRadius
  refine ⟨by positivity, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (by linarith : faces L ≤ faces L + 1)
    (by positivity : 0 ≤ 8 * ((m:ℝ)*δ^2 / (32*(faces L + 1))))).trans_eq ?_
  field_simp
  ring

/-- At least m large plaquettes anywhere, with the normalization included. -/
theorem peierls_many (hm : 0 < m) (hd : 0 < δ) (hb : 0 ≤ β)
    (ht : threshold L n m δ ≤ β) :
    (gibbs L n β).real (many n δ m) ≤ penalty n m β δ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨hr,hp⟩ := comparison_budget L hm hd
  let ρ := comparisonRadius L m δ
  have he : bonds L * (-Real.log (ballMass n ρ)) ≤ β * δ^2 * m / (8*n) := by
    refine (mul_le_mul_of_nonneg_left (haar_entropy n hr)
      (show 0 ≤ bonds L from Nat.cast_nonneg _)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    rw [threshold, div_le_iff₀ (by positivity)] at ht
    linarith
  have hb' : 0 ≤ β / n := by positivity
  refine (action_tail hb' hr (measurable_many δ m) (fun _ hx => many_cost hd.le hx)).trans ?_
  rw [penalty, ← Real.exp_log (ballMass_pos n hr), ← Real.exp_nat_mul,
    ← Real.exp_sub, Real.exp_le_exp]
  change -(β/n) * (m*δ^2/2 - faces L * (8*ρ^2)) - bonds L * Real.log (ballMass n ρ)
    ≤ -β * δ^2 * m / (8*n)
  rw [show -β * δ^2 * m / (8*n) = -(β/n) * (m*δ^2/8) by ring]
  rw [show β * δ^2 * m / (8*n) = (β/n) * (m*δ^2/8) by ring] at he
  change faces L * (8*ρ^2) ≤ _ at hp
  linarith [mul_le_mul_of_nonneg_left hp hb']

theorem peierls_faces (S : Finset (ConcretePlaquette 4 L)) (hs : S.Nonempty)
    (hd : 0 < δ) (hb : 0 ≤ β) (ht : threshold L n S.card δ ≤ β) :
    (gibbs L n β).real (bad n δ S) ≤ penalty n S.card β δ := by
  refine le_trans (measureReal_mono ?_) (peierls_many hs.card_pos hd hb ht)
  exact fun _ ha => Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr ⟨le_rfl,ha⟩⟩

/-- The closed small-field region uses every face, including seams. -/
def region (L n : ℕ) [NeZero L] (δ : ℝ) : Set (Config 4 L n) :=
  {A | ∀ p : ConcretePlaquette 4 L, radius (plaquetteHolonomy A p) ≤ δ}

theorem measurable_region : MeasurableSet (region L n δ) := by
  rw [region, Set.setOf_forall]
  exact MeasurableSet.iInter fun p => measurableSet_le
    (radius_cont.measurable.comp (measurable_plaquetteHolonomy p)) measurable_const

theorem peierls_complement (hd : 0 < δ) (hb : 0 ≤ β) (ht : threshold L n 1 δ ≤ β) :
    (gibbs L n β).real (region L n δ)ᶜ ≤ penalty n 1 β δ := by
  refine le_trans (measureReal_mono ?_) (peierls_many one_pos hd hb ht)
  intro A h
  obtain ⟨p,hp⟩ := not_forall.mp (show ¬ ∀ p : ConcretePlaquette 4 L,
    radius (plaquetteHolonomy A p) ≤ δ from h)
  exact Set.mem_iUnion.mpr ⟨{p},Set.mem_iUnion.mpr ⟨by simp, by
    simpa [bad] using (le_of_not_ge hp)⟩⟩

theorem region_mass (hd : 0 < δ) (hb : 0 ≤ β) (ht : threshold L n 1 δ ≤ β) :
    1 - penalty n 1 β δ ≤ (gibbs L n β).real (region L n δ) := by
  have h := peierls_complement hd hb ht
  rw [measureReal_compl measurable_region, probReal_univ] at h
  linarith

end YangMills.RG.Balaban

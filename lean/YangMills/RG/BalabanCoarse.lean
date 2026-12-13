import YangMills.RG.BalabanWeight
import YangMills.RG.BalabanLog

/-!
# Four fine faces in one axial frame

The coarse loop is an ordered product in the actual group, including on
periodic seams. The four starting sites all belong to the same block.
-/

noncomputable section
namespace YangMills.RG.Balaban
open GaugeConfig Plaquette Finset
open scoped Matrix.Norms.Frobenius
variable {L n : ℕ} [NeZero L] [NeZero n] {δ : ℝ}

omit [NeZero L] in
theorem child_base (p : ConcretePlaquette 4 L) (ij : Fin 2 × Fin 2) :
    base (child (p,ij)).site = p.site := by
  funext k
  apply Fin.ext
  have := ij.1.isLt
  have := ij.2.isLt
  simp only [base, child]
  split_ifs <;> omega

omit [NeZero n] in
theorem axial_cell (a b c d e f g h k u z t : SU n)
    (ha : a = 1) (hc : c = 1) (hz : z = 1) :
    a*b*(d*h)*(e*f)⁻¹*(c*g)⁻¹ =
      (b*d*k⁻¹*z⁻¹) * (k*h*f⁻¹*t⁻¹) * (a*z*u⁻¹*c⁻¹) * (u*t*e⁻¹*g⁻¹) := by
  rw [ha,hc,hz]
  group

omit [NeZero n] in
/-- The order matters. Two root edges and the increasing two-step path
are tree edges, so no additional parallel transports are needed. -/
theorem axial_plaquetteHolonomy_blockMap (A : Config 4 (2*L) n) (p : ConcretePlaquette 4 L) :
    plaquetteHolonomy (blockMap L A) p =
      plaquetteHolonomy (fixed A) (child (p,1,0)) *
      plaquetteHolonomy (fixed A) (child (p,1,1)) *
      plaquetteHolonomy (fixed A) (child (p,0,0)) *
      plaquetteHolonomy (fixed A) (child (p,0,1)) := by
  have ha := (fixed_sublinks A p.site p.dir1).1
  have hc := (fixed_sublinks A p.site p.dir2).1
  have hz := tree_edge A p.site (s:=insert p.dir1 ∅) (i:=p.dir2) (by simpa using p.hlt)
  rw [link, corner_insert _ (notMem_empty _), corner_empty] at hz
  rw [← block_fixed A]
  obtain ⟨x,hx⟩ := gaugeConfigEquiv.surjective (fixed A)
  rw [← hx] at ha hc hz ⊢
  obtain ⟨h0,h1,h2,h3⟩ := child_sites p
  have hcomm : ∀ s : FinBox 4 (2*L), (s.shift p.dir2).shift p.dir1 =
      (s.shift p.dir1).shift p.dir2 := fun s => FinBox.shift_comm s _ _ p.hlt.ne'
  rw [blockMap_gaugeConfigEquiv]
  simp only [links_hol, fineEdgeAPos, fineEdgeBPos, fineEdgeA, fineEdgeB,
    h0,h1,h2,h3, coarseSiteEmbed_shift]
  simp only [show ∀ i j, (child (p,i,j)).dir1 = p.dir1 from fun _ _ => rfl,
    show ∀ i j, (child (p,i,j)).dir2 = p.dir2 from fun _ _ => rfl, hcomm]
  exact axial_cell _ _ _ _ _ _ _ _ _ _ _ _ ha hc hz

theorem coarse_radius (A : Config 4 (2*L) n) (p : ConcretePlaquette 4 L) :
    radius (plaquetteHolonomy (blockMap L A) p) ≤
      ∑ ij : Fin 2 × Fin 2, radius (plaquetteHolonomy A (child (p,ij))) := by
  rw [axial_plaquetteHolonomy_blockMap, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, add_comm, ← add_assoc]
  simp_rw [← fixed_radius A]
  exact (radius_mul _ _).trans (add_le_add_left
    ((radius_mul _ _).trans (add_le_add_left (radius_mul _ _) _)) _)

theorem coarse_face_of_good {A : Config 4 (2*L) n} (p : ConcretePlaquette 4 L)
    (h : Good A δ p.site) :
    radius (plaquetteHolonomy (blockMap L A) p) ≤ 4 * δ := by
  refine (coarse_radius A p).trans ((sum_le_sum
    (fun ij _ => h _ (child_base p ij))).trans_eq ?_)
  simp [sum_const, nsmul_eq_mul]

theorem block_region : Set.MapsTo (blockMap L) (region (2*L) n δ) (region L n (4*δ)) :=
  fun _ ha p => coarse_face_of_good p (fun q _ => ha q)

/-- One closed threshold for the coarse and axial charts. -/
def cutoff (n : ℕ) : ℝ := 1 / (6 * Real.sqrt n)

theorem cutoff_pos (n : ℕ) [NeZero n] : 0 < cutoff n := by
  have : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold cutoff
  positivity

theorem chart_at_cutoff {r : ℝ} (hd : δ ≤ cutoff n) (hr : 0 ≤ r) (hu : r ≤ 6*δ)
    {U : SU n} (h : radius U ≤ r) : Controlled U r ∧ ∃! H, Chart U H := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn
  rw [cutoff, le_div_iff₀ (by positivity)] at hd
  have hp : r * Real.sqrt n ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (n:ℝ))]
  have hc : r < 2 := by nlinarith
  have hw : (n:ℝ)*r^2 < 16 := by
    have hh := pow_le_pow_left₀ (by positivity) hp 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hh
    linarith
  exact ⟨controlled U h hc hw, unique_chart h hc hw⟩

theorem coarse_small {A : Config 4 (2*L) n} (p : ConcretePlaquette 4 L)
    (h : Good A δ p.site) (hd : 0 ≤ δ) (hu : δ ≤ cutoff n) :
    let U := plaquetteHolonomy (blockMap L A) p
    radius U ≤ 4*δ ∧ defect U ≤ 8*δ^2/n ∧ Controlled U (4*δ) ∧ ∃! H, Chart U H := by
  have hr := coarse_face_of_good p h
  refine ⟨hr, ?_, chart_at_cutoff hu (by positivity) (by linarith) hr⟩
  rw [defect_eq]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ radius (plaquetteHolonomy (blockMap L A) p) from norm_nonneg _) hr 2)
    (by positivity : 0 ≤ 2*(n:ℝ))).trans_eq (by ring)

end YangMills.RG.Balaban

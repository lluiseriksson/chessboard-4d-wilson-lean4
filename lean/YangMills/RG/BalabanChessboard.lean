import YangMills.RG.BalabanBlockCount

/-! Conditional volume-uniform bounds at a single blocking step.
The only chessboard input concerns one plane at the specified fine volume.
The hypothesis `SinglePlaneChessboard` itself is not proved in this file and
remains open; `BalabanChessboardProof` proves the parity-class chessboard
estimate from site-plane reflection positivity and derives unconditional
analogues of the estimates below with constants weaker by a factor four. -/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset

def planeFaces (N : ℕ) (π : BlockMono.Plane 4) : Finset (ConcretePlaquette 4 N) :=
  univ.filter (fun p => p.dir1 = π.1.1 ∧ p.dir2 = π.1.2)

def SinglePlaneChessboard (N n : ℕ) [NeZero N] [NeZero n] (β δ : ℝ) : Prop :=
  ∀ (π : BlockMono.Plane 4) (S : Finset (ConcretePlaquette 4 N)), S ⊆ planeFaces N π →
    (gibbs N n β).real (bad n δ S)
      ≤ (gibbs N n β).real (bad n δ (planeFaces N π)) ^ ((S.card : ℝ) / (N : ℝ) ^ 4)

def uniformThreshold (n : ℕ) (δ : ℝ) : ℝ :=
  max (32 * n / δ ^ 2 * entropy n (δ / Real.sqrt 224)) (96 * n * Real.log 96 / δ ^ 2)

theorem card_planeFaces (N : ℕ) (π : BlockMono.Plane 4) :
    (planeFaces N π).card = N^4 := by
  let f (x : FinBox 4 N) : ConcretePlaquette 4 N := ⟨x, π.1.1, π.1.2, π.2⟩
  have he : planeFaces N π = univ.image f := by
    ext p
    rcases p with ⟨x,i,j,h⟩
    simp only [planeFaces, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨y,hy⟩
      exact ⟨(congrArg ConcretePlaquette.dir1 hy).symm, (congrArg ConcretePlaquette.dir2 hy).symm⟩
  rw [he, card_image_of_injective _ (fun _ _ h => congrArg ConcretePlaquette.site h),
    card_univ, card_sites]

theorem entropy_antitone (n : ℕ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    entropy n s ≤ entropy n r := by
  have hm : mesh n s ≤ mesh n r :=
    Nat.add_le_add_right (Nat.floor_mono
      (div_le_div_of_nonneg_left (by positivity) hr hrs)) _
  unfold entropy
  gcongr

private theorem radius_plane_le (N : ℕ) [NeZero N] {δ : ℝ} (hd : 0 < δ) :
    δ / Real.sqrt 224 ≤ comparisonRadius N (N^4) δ := by
  have hv : (1:ℝ) ≤ (N:ℝ)^4 := by exact_mod_cast (show 0 < N^4 from pow_pos (NeZero.pos N) _)
  rw [comparisonRadius, faces, card_plaquettes, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.sqrt_sq hd.le, ← Real.sqrt_div (sq_nonneg _), Real.sq_sqrt (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg δ)]

theorem threshold_plane_le {L n : ℕ} [NeZero L] {δ : ℝ} (hd : 0 < δ) :
    threshold (2 * L) n ((2 * L) ^ 4) δ ≤ 32 * n / δ ^ 2 * entropy n (δ / Real.sqrt 224) := by
  have hL := NeZero.pos L
  let N := 2*L
  have he := entropy_antitone n (by positivity) (radius_plane_le N hd)
  refine le_trans (b := 32*n/δ^2 * entropy n (comparisonRadius N (N^4) δ)) ?_
    (mul_le_mul_of_nonneg_left he (by positivity))
  change threshold N n (N^4) δ ≤ _
  rw [threshold, bonds, card_posEdges, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (0 : ℝ) < N := by unfold N; positivity
  apply le_of_eq
  field_simp
  ring

/-- Select a largest plane class. This also covers the empty family. -/
theorem largest_plane {N : ℕ} (S : Finset (ConcretePlaquette 4 N)) :
    ∃ (π : BlockMono.Plane 4) (T : Finset (ConcretePlaquette 4 N)),
      T ⊆ S ∧ T ⊆ planeFaces N π ∧ S.card ≤ 6 * T.card := by
  let f (p : ConcretePlaquette 4 N) : BlockMono.Plane 4 := ⟨(p.dir1,p.dir2), p.hlt⟩
  let T (π : BlockMono.Plane 4) := S.filter (fun p => f p = π)
  have hn : (univ : Finset (BlockMono.Plane 4)).Nonempty :=
    ⟨⟨(0,1), by decide⟩, mem_univ _⟩
  obtain ⟨π,_,hπ⟩ := exists_max_image univ (fun π => (T π).card) hn
  refine ⟨π, T π, filter_subset _ _, ?_, ?_⟩
  · intro p hp
    rw [← (mem_filter.mp hp).2]
    exact mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩
  · have hs : S.card = ∑ σ, (T σ).card :=
      card_eq_sum_card_fiberwise (f := f) (s := S) (t := univ) (fun _ _ => mem_univ _)
    rw [hs]
    exact (sum_le_sum hπ).trans_eq (by rw [sum_const, card_univ, card_plane, smul_eq_mul])

/-- Lemma 5.1. Disseminate the largest class, then use the full-plane Peierls bound. -/
theorem uniform_peierls_faces_of_chessboard {L n : ℕ} [NeZero L] [NeZero n]
    {δ β : ℝ} (hd : 0 < δ) (hb : 0 ≤ β)
    (hβ : 32 * n / δ ^ 2 * entropy n (δ / Real.sqrt 224) ≤ β)
    (hchess : SinglePlaneChessboard (2 * L) n β δ)
    (S : Finset (ConcretePlaquette 4 (2 * L))) :
    (gibbs (2 * L) n β).real (bad n δ S) ≤ Real.exp (-β * δ ^ 2 * S.card / (48 * n)) := by
  obtain ⟨π,T,hT,hπ,hc⟩ := largest_plane S
  have hL := NeZero.pos L
  let P := planeFaces (2*L) π
  have hp : P.card = (2*L)^4 := card_planeFaces _ _
  have hn : P.Nonempty := card_pos.mp (by rw [hp]; positivity)
  have ht : threshold (2*L) n P.card δ ≤ β := by rw [hp]; exact (threshold_plane_le hd).trans hβ
  have hm := peierls_faces P hn hd hb ht
  have hsub : bad n δ S ⊆ bad n δ T := fun _ h p hpt => h p (hT hpt)
  refine (measureReal_mono hsub).trans ((hchess π T hπ).trans
    ((Real.rpow_le_rpow (by positivity) hm (by positivity)).trans ?_))
  rw [penalty, hp, Nat.cast_pow, ← Real.exp_mul, Real.exp_le_exp]
  have hv : (0:ℝ) < ↑(2*L : ℕ) := by positivity
  have hr : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hc' : (S.card : ℝ) ≤ 6 * T.card := by exact_mod_cast hc
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hc' hb]

variable {L n : ℕ}

abbrev FacesAt (y : FinBox 4 L) :=
  {p : ConcretePlaquette 4 (2*L) // base p.site = y}

/-- All sixteen offsets and all six ordered coordinate planes occur. -/
def facesAtEquiv (y : FinBox 4 L) : FacesAt y ≃ Axes × BlockMono.Plane 4 where
  toFun p := (offset p.val.site, ⟨(p.val.dir1,p.val.dir2),p.val.hlt⟩)
  invFun q := ⟨⟨corner y q.1,q.2.1.1,q.2.1.2,q.2.2⟩,base_corner _ _⟩
  left_inv := by
    rintro ⟨⟨x,i,j,h⟩,hx⟩
    change base x = y at hx
    subst y
    apply Subtype.ext
    dsimp only
    rw [corner_base]
  right_inv := by
    rintro ⟨s,π⟩
    simp only [offset_corner]

theorem card_facesAt (y : FinBox 4 L) : Fintype.card (FacesAt y) = 96 := by
  rw [Fintype.card_congr (facesAtEquiv y), Fintype.card_prod, card_plane]
  simp [Axes]

abbrev Selection (B : Finset (FinBox 4 L)) := (y : B) → FacesAt y.val

def selected (B : Finset (FinBox 4 L)) (f : Selection B) :=
  univ.image (fun y : B => (f y).val)

theorem card_selected (B : Finset (FinBox 4 L)) (f : Selection B) :
    (selected B f).card = B.card := by
  have hi : Function.Injective (fun y : B => (f y).val) := by
    intro x y he
    dsimp only at he
    apply Subtype.ext
    rw [← (f x).property, ← (f y).property, he]
  rw [selected, card_image_of_injective _ hi, card_univ, Fintype.card_coe]

theorem card_selections (B : Finset (FinBox 4 L)) :
    Fintype.card (Selection B) = 96 ^ B.card := by
  simp [Selection, Fintype.card_pi, card_facesAt]

theorem contains_subset [NeZero L] (B : Finset (FinBox 4 L)) (n : ℕ) (δ : ℝ) :
    contains n δ B ⊆ ⋃ f : Selection B, bad n δ (selected B f) := by
  intro A hA
  have hw (y : B) : ∃ p : FacesAt y.val, δ ≤ radius (plaquetteHolonomy A p.val) := by
    obtain ⟨p,hp,he⟩ := mem_image.mp (show y.val ∈ blocks A δ from hA y.property)
    exact ⟨⟨p,he⟩,(mem_filter.mp hp).2.le⟩
  choose f hf using hw
  refine Set.mem_iUnion.mpr ⟨f, ?_⟩
  intro p hp
  obtain ⟨y,_,rfl⟩ := mem_image.mp hp
  exact hf y

private theorem absorb_choices [NeZero n] {δ β : ℝ} (hd : 0 < δ)
    (hβ : 96 * n * Real.log 96 / δ^2 ≤ β) (m : ℕ) :
    (96:ℝ)^m * Real.exp (-β * δ^2 * m / (48*n)) ≤ Real.exp (-β * δ^2 * m / (96*n)) := by
  have he : (96:ℝ)^m = Real.exp (m * Real.log 96) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 96)]
  rw [he, ← Real.exp_add, Real.exp_le_exp]
  rw [div_le_iff₀ (by positivity)] at hβ
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) m)]

/-- Lemma 5.2. Union over one witness per block, including the empty selection. -/
theorem uniform_peierls_of_chessboard {L n : ℕ} [NeZero L] [NeZero n]
    {δ β : ℝ} (hd : 0 < δ) (hb : 0 ≤ β) (hβ : uniformThreshold n δ ≤ β)
    (hchess : SinglePlaneChessboard (2 * L) n β δ)
    (B : Finset (FinBox 4 L)) :
    (gibbs (2 * L) n β).real (contains n δ B) ≤ Real.exp (-β * δ ^ 2 * B.card / (96 * n)) := by
  obtain ⟨ht,ha⟩ := max_le_iff.mp hβ
  refine (measureReal_mono (contains_subset B n δ)).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  have h (f : Selection B) : (gibbs (2*L) n β).real (bad n δ (selected B f)) ≤
      Real.exp (-β * δ^2 * B.card / (48*n)) := by
    simpa only [card_selected] using uniform_peierls_faces_of_chessboard hd hb ht hchess (selected B f)
  refine (sum_le_sum (s := univ) (fun f _ => h f)).trans ?_
  rw [sum_const, card_univ, card_selections, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact absorb_choices hd ha _

/-- Lemma 5.3. Linearity of expectation requires no independence of blocks. -/
theorem expected_blocks_le_of_chessboard {L n : ℕ} [NeZero L] [NeZero n]
    {δ β : ℝ} (hd : 0 < δ) (hb : 0 ≤ β) (hβ : uniformThreshold n δ ≤ β)
    (hchess : SinglePlaneChessboard (2 * L) n β δ) :
    ∫ A, ((blocks A δ).card : ℝ) ∂(gibbs (2 * L) n β)
      ≤ (L : ℝ) ^ 4 * Real.exp (-β * δ ^ 2 / (96 * n)) := by
  rw [integral_blockCount]
  have h (y : FinBox 4 L) : (gibbs (2*L) n β).real (contains n δ {y}) ≤
      Real.exp (-β * δ^2 / (96*n)) := by
    simpa using uniform_peierls_of_chessboard hd hb hβ hchess {y}
  refine (sum_le_sum (fun y _ => h y)).trans_eq ?_
  rw [sum_const, card_univ, card_sites, nsmul_eq_mul, Nat.cast_pow]

end YangMills.RG.BalabanCubeBridge

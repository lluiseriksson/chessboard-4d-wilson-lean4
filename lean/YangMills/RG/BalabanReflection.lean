import YangMills.RG.BalabanTranslation
import YangMills.ClayCore.SchurNormOne
import YangMills.RG.ReflectionPositivityProduct
import YangMills.RG.ChessboardAbstract

/-!
# Site-plane reflections of the periodic four-dimensional Wilson lattice

For a direction `k` and `m < L` the pair of hyperplanes `x_k = m` and
`x_k = m + L` of the torus of side `2 * L` consists of lattice sites.  The
reflection `x_k ↦ 2 m - x_k` maps links to links (reversing the links in
direction `k`), fixes the links inside the two hyperplanes, and exchanges the
two open halves.  Every plaquette lies in one of the two closed halves.

This file proves that the Wilson law `gibbs (2 * L) n β` is reflection positive
across these planes, **for every real `β`** (site-plane reflection positivity is
a Markov property and needs no sign condition), and derives the reflection
Cauchy–Schwarz inequality for large-plaquette events.

Reflection positivity across planes bisecting links is not proved here.
-/

noncomputable section
namespace YangMills.RG.BalabanCubeBridge
open YangMills YangMills.RG YangMills.RG.Plaquette YangMills.RG.Balaban
open MeasureTheory GaugeConfig Finset
open YangMills.RG.Chessboard (inPlus cellRefl cellRefl_val cellRefl_invol cellRefl_plus)

variable {L n : ℕ} [NeZero L] [NeZero n]

/-! ### Reflections of one coordinate -/

/-- Reflection of sites `t ↦ 2 m - t` modulo `2 L`. -/
def siteRefl (L m : ℕ) (hm : m < L) (t : Fin (2 * L)) : Fin (2 * L) :=
  ⟨if t.val ≤ 2 * m then 2 * m - t.val else 2 * L + 2 * m - t.val, by
    have := t.isLt
    split_ifs <;> omega⟩

omit [NeZero L] in
theorem siteRefl_val (m : ℕ) (hm : m < L) (t : Fin (2 * L)) :
    (siteRefl L m hm t).val =
      if t.val ≤ 2 * m then 2 * m - t.val else 2 * L + 2 * m - t.val := rfl

omit [NeZero L] in
theorem siteRefl_invol (m : ℕ) (hm : m < L) (t : Fin (2 * L)) :
    siteRefl L m hm (siteRefl L m hm t) = t := by
  apply Fin.ext
  have := t.isLt
  simp only [siteRefl_val]
  split_ifs <;> omega

/-- The coordinate map: cell reflection for objects occupying the interval
`[t, t + 1]`, site reflection for objects sitting at `t`. -/
def coordRefl (L m : ℕ) (hm : m < L) (c : Bool) (t : Fin (2 * L)) : Fin (2 * L) :=
  if c then cellRefl L m hm t else siteRefl L m hm t

omit [NeZero L] in
theorem coordRefl_invol (m : ℕ) (hm : m < L) (c : Bool) (t : Fin (2 * L)) :
    coordRefl L m hm c (coordRefl L m hm c t) = t := by
  cases c
  · exact siteRefl_invol m hm t
  · exact cellRefl_invol m hm t

/-- Reflect coordinate `k` of a site. -/
def reflSite (k : Fin 4) (m : ℕ) (hm : m < L) (c : Bool) (x : FinBox 4 (2 * L)) :
    FinBox 4 (2 * L) :=
  Function.update x k (coordRefl L m hm c (x k))

omit [NeZero L] in
theorem reflSite_invol (k : Fin 4) (m : ℕ) (hm : m < L) (c : Bool) (x : FinBox 4 (2 * L)) :
    reflSite k m hm c (reflSite k m hm c x) = x := by
  funext l
  by_cases hl : l = k
  · subst hl
    simp only [reflSite, Function.update_self, coordRefl_invol]
  · simp only [reflSite, Function.update_of_ne hl]

omit [NeZero L] in
@[simp] theorem reflSite_self (k : Fin 4) (m : ℕ) (hm : m < L) (c : Bool)
    (x : FinBox 4 (2 * L)) : reflSite k m hm c x k = coordRefl L m hm c (x k) := by
  simp only [reflSite, Function.update_self]

theorem shift_self_val (x : FinBox 4 (2 * L)) (i : Fin 4) :
    ((x.shift i) i).val = if (x i).val + 1 < 2 * L then (x i).val + 1 else 0 := by
  have h := (x i).isLt
  simp only [FinBox.shift, if_true]
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · have : (x i).val + 1 = 2 * L := by omega
    rw [this, Nat.mod_self]

theorem shift_ne (x : FinBox 4 (2 * L)) {i l : Fin 4} (h : l ≠ i) : (x.shift i) l = x l := by
  simp only [FinBox.shift, h, if_false]

theorem reflSite_shift_ne (k : Fin 4) (m : ℕ) (hm : m < L) (c : Bool) (x : FinBox 4 (2 * L))
    {i : Fin 4} (h : i ≠ k) :
    reflSite k m hm c (x.shift i) = (reflSite k m hm c x).shift i := by
  funext l
  by_cases hl : l = k
  · subst hl
    rw [shift_ne _ (Ne.symm h), reflSite_self, reflSite_self, shift_ne _ (Ne.symm h)]
  · by_cases hi : l = i
    · subst hi
      apply Fin.ext
      simp only [reflSite, Function.update_of_ne hl, FinBox.shift, if_true]
    · rw [shift_ne _ hi]
      simp only [reflSite, Function.update_of_ne hl]
      rw [shift_ne _ hi]

/-- The site reflection of a shifted site is the cell reflection. -/
theorem reflSite_shift_self (k : Fin 4) (m : ℕ) (hm : m < L) (x : FinBox 4 (2 * L)) :
    reflSite k m hm false (x.shift k) = reflSite k m hm true x := by
  funext l
  by_cases hl : l = k
  · subst hl
    apply Fin.ext
    have h := (x l).isLt
    simp only [reflSite_self, coordRefl, Bool.false_eq_true, if_false, if_true, siteRefl_val,
      cellRefl_val, shift_self_val]
    split_ifs <;> omega
  · simp only [reflSite, Function.update_of_ne hl]
    exact shift_ne _ hl

/-- The site reflection is the shift of the cell reflection. -/
theorem reflSite_eq_shift (k : Fin 4) (m : ℕ) (hm : m < L) (x : FinBox 4 (2 * L)) :
    reflSite k m hm false x = (reflSite k m hm true x).shift k := by
  funext l
  by_cases hl : l = k
  · subst hl
    apply Fin.ext
    have h := (x l).isLt
    rw [shift_self_val]
    simp only [reflSite_self, coordRefl, Bool.false_eq_true, if_false, if_true, siteRefl_val,
      cellRefl_val]
    split_ifs <;> omega
  · rw [shift_ne _ hl]
    simp only [reflSite, Function.update_of_ne hl]

/-! ### The reflection of links -/

/-- The positive link at `x` in direction `d`. -/
def pe {N : ℕ} (x : FinBox 4 N) (d : Fin 4) : PosEdge 4 N := ⟨⟨x, d, true⟩, rfl⟩

theorem pe_eta {N : ℕ} (e : PosEdge 4 N) : pe e.1.source e.1.dir = e := by
  rcases e with ⟨⟨x, d, b⟩, h⟩
  change b = true at h
  subst h
  rfl

/-- Reflection of positive links. Links in direction `k` are reversed. -/
def edgeRefl (k : Fin 4) (m : ℕ) (hm : m < L) (e : PosEdge 4 (2 * L)) : PosEdge 4 (2 * L) :=
  pe (reflSite k m hm (decide (e.1.dir = k)) e.1.source) e.1.dir

/-- The links strictly on the plus side. -/
def edgePlus (k : Fin 4) (m : ℕ) (e : PosEdge 4 (2 * L)) : Prop :=
  if e.1.dir = k then inPlus L m (e.1.source k)
  else m < (e.1.source k).val ∧ (e.1.source k).val < m + L

theorem sunHaar_inv : MeasurePreserving (fun g : SU n => g⁻¹) (sunHaarProb n) (sunHaarProb n) := by
  letI := instSecondCountableSUN n
  haveI : (sunHaarProb n).IsInvInvariant := by
    refine ⟨?_⟩
    haveI : IsProbabilityMeasure (sunHaarProb n).inv := by
      constructor
      change Measure.map Inv.inv (sunHaarProb n) Set.univ = 1
      rw [Measure.map_apply measurable_inv MeasurableSet.univ]
      simp
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace (sunHaarProb n).inv (sunHaarProb n)
    have hc : (sunHaarProb n).inv.haarScalarFactor (sunHaarProb n) = 1 := by
      simpa [ENNReal.smul_def] using
        (congrArg (fun ν : Measure (SU n) => ν Set.univ) h).symm
    rw [hc] at h
    refine h.trans ?_
    ext s hs
    simp
  exact Measure.measurePreserving_inv (sunHaarProb n)

/-- The reflection data of the torus across the site planes `x_k = m, m + L`. -/
def torusReflection (n : ℕ) [NeZero n] (k : Fin 4) (m : ℕ) (hm : m < L) :
    ReflPos.Reflection (PosEdge 4 (2 * L)) (SU n) (sunHaarProb n) where
  r := edgeRefl k m hm
  j e := if e.1.dir = k then fun g => g⁻¹ else id
  P := edgePlus k m
  r_invol e := by
    rcases e with ⟨⟨x, d, b⟩, h⟩
    change b = true at h
    subst h
    change pe (reflSite k m hm (decide (d = k)) (reflSite k m hm (decide (d = k)) x)) d = _
    rw [reflSite_invol]
    rfl
  j_meas e := by
    by_cases h : e.1.dir = k
    · simp only [h, if_true]; exact sunHaar_inv
    · simp only [h, if_false]; exact MeasurePreserving.id _
  j_invol e g := by
    by_cases h : e.1.dir = k
    · simp only [edgeRefl, pe, h, if_true, inv_inv]
    · simp only [edgeRefl, pe, h, if_false, id]
  disj e he := by
    have hx := (e.1.source k).isLt
    by_cases h : e.1.dir = k
    · simp only [edgePlus, h, if_true] at he
      simp only [edgePlus, edgeRefl, pe, h, if_true, decide_true, reflSite_self, coordRefl]
      exact (cellRefl_plus m hm _).not.mpr (not_not.mpr he)
    · simp only [edgePlus, h, if_false] at he
      simp only [edgePlus, edgeRefl, pe, h, if_false, decide_false, reflSite_self, coordRefl,
        Bool.false_eq_true, siteRefl_val]
      split_ifs <;> omega
  fix e h1 h2 := by
    have hx := (e.1.source k).isLt
    by_cases h : e.1.dir = k
    · simp only [edgePlus, h, if_true] at h1
      simp only [edgePlus, edgeRefl, pe, h, if_true, decide_true, reflSite_self, coordRefl] at h2
      exact absurd ((cellRefl_plus m hm _).mpr h1) h2
    · simp only [edgePlus, h, if_false] at h1
      simp only [edgePlus, edgeRefl, pe, h, if_false, decide_false, reflSite_self, coordRefl,
        Bool.false_eq_true, siteRefl_val] at h2
      refine ⟨?_, fun g => by simp only [h, if_false, id]⟩
      have hfix : reflSite k m hm false e.1.source = e.1.source := by
        funext l
        by_cases hl : l = k
        · subst hl
          apply Fin.ext
          simp only [reflSite_self, coordRefl, Bool.false_eq_true, if_false, siteRefl_val]
          split_ifs at h2 ⊢ <;> omega
        · simp only [reflSite, Function.update_of_ne hl]
      simp only [edgeRefl, h, decide_false, hfix]
      exact pe_eta e


/-! ### Holonomies under the reflection -/

open Matrix in
open scoped Matrix.Norms.Frobenius in
omit [NeZero n] in
theorem radius_conj (g x : SU n) : radius (g * x * g⁻¹) = radius x := by
  have hu : g.valᴴ * g.val = 1 := mem_unitaryGroup_iff'.mp g.property.1
  have hu' : g.val * g.valᴴ = 1 := mem_unitaryGroup_iff.mp g.property.1
  have hl (A : Mat n) : ‖g.val * A‖ = ‖A‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [frobenius_sq, frobenius_sq, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc g.valᴴ, hu, Matrix.one_mul]
  have hr (A : Mat n) : ‖A * g.valᴴ‖ = ‖A‖ := by
    rw [← frobenius_norm_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hl,
      frobenius_norm_conjTranspose]
  change ‖g.val * x.val * g.valᴴ - 1‖ = ‖x.val - 1‖
  rw [show g.val * x.val * g.valᴴ - 1 = g.val * (x.val - 1) * g.valᴴ by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu'], hr, hl]

open Matrix in
open scoped Matrix.Norms.Frobenius in
omit [NeZero n] in
theorem radius_sq_le (U : SU n) : radius U ^ 2 ≤ 4 * n := by
  have hu : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.property.1
  have h1 : ‖U.val‖ ^ 2 = n := by
    rw [frobenius_sq, hu, Matrix.trace_one]
    simp
  have h2 : ‖(1 : Mat n)‖ ^ 2 = n := by
    rw [frobenius_sq, conjTranspose_one, Matrix.one_mul, Matrix.trace_one]
    simp
  have h3 : radius U ≤ ‖U.val‖ + ‖(1 : Mat n)‖ := norm_sub_le _ _
  have h4 : 0 ≤ radius U := norm_nonneg _
  nlinarith [sq_nonneg (‖U.val‖ - ‖(1 : Mat n)‖), norm_nonneg U.val, norm_nonneg (1 : Mat n)]

theorem defect_nonneg' (U : SU n) : 0 ≤ defect U := by
  rw [defect_eq]; positivity

theorem defect_le_two (U : SU n) : defect U ≤ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [defect_eq, div_le_iff₀ (by positivity)]
  linarith [radius_sq_le U]

omit [NeZero n] in
private theorem radius_case1 (a b c d : SU n) :
    radius (a⁻¹ * b * (c⁻¹)⁻¹ * d⁻¹) = radius (a * d * c⁻¹ * b⁻¹) := by
  rw [show a⁻¹ * b * (c⁻¹)⁻¹ * d⁻¹ = a⁻¹ * (a * d * c⁻¹ * b⁻¹)⁻¹ * (a⁻¹)⁻¹ by group,
    radius_conj, radius_inv]

omit [NeZero n] in
private theorem radius_case2 (a b c d : SU n) :
    radius (a * b⁻¹ * c⁻¹ * (d⁻¹)⁻¹) = radius (c * b * a⁻¹ * d⁻¹) := by
  rw [show a * b⁻¹ * c⁻¹ * (d⁻¹)⁻¹ = d⁻¹ * (c * b * a⁻¹ * d⁻¹)⁻¹ * (d⁻¹)⁻¹ by group,
    radius_conj, radius_inv]

variable (k : Fin 4) (m : ℕ) (hm : m < L)

/-- Reflection of plaquettes: cell reflection of the base site in the
directions spanned by the plaquette, site reflection otherwise. -/
def plRefl (p : ConcretePlaquette 4 (2 * L)) : ConcretePlaquette 4 (2 * L) :=
  ⟨reflSite k m hm (decide (k = p.dir1 ∨ k = p.dir2)) p.site, p.dir1, p.dir2, p.hlt⟩

omit [NeZero L] in
theorem plRefl_invol (p : ConcretePlaquette 4 (2 * L)) :
    plRefl k m hm (plRefl k m hm p) = p := by
  rcases p with ⟨x, i, j, h⟩
  change (⟨reflSite k m hm (decide (k = i ∨ k = j))
    (reflSite k m hm (decide (k = i ∨ k = j)) x), i, j, h⟩ : ConcretePlaquette 4 (2 * L)) = _
  rw [reflSite_invol]

omit [NeZero n] in
theorem config_pe (X : Links 4 (2 * L) n) (x : FinBox 4 (2 * L)) (d : Fin 4) :
    gaugeConfigEquiv X (⟨x, d, true⟩ : ConcreteEdge 4 (2 * L)) = X (pe x d) := rfl

omit [NeZero L] in
theorem θ_pe_self (X : Links 4 (2 * L) n) (x : FinBox 4 (2 * L)) :
    (torusReflection n k m hm).θ X (pe x k) = (X (pe (reflSite k m hm true x) k))⁻¹ := by
  simp [ReflPos.Reflection.θ, torusReflection, edgeRefl, pe]

omit [NeZero L] in
theorem θ_pe_ne {d : Fin 4} (hd : d ≠ k) (X : Links 4 (2 * L) n) (x : FinBox 4 (2 * L)) :
    (torusReflection n k m hm).θ X (pe x d) = X (pe (reflSite k m hm false x) d) := by
  simp [ReflPos.Reflection.θ, torusReflection, edgeRefl, pe, hd]

/-- The reflected configuration has, up to conjugation and inversion, the
holonomies of the reflected plaquettes. -/
theorem radius_hol_refl (X : Links 4 (2 * L) n) (p : ConcretePlaquette 4 (2 * L)) :
    radius (plaquetteHolonomy (gaugeConfigEquiv ((torusReflection n k m hm).θ X)) p) =
      radius (plaquetteHolonomy (gaugeConfigEquiv X) (plRefl k m hm p)) := by
  rcases p with ⟨x, i, j, hij⟩
  by_cases hi : k = i
  · subst hi
    have hj : j ≠ k := (ne_of_lt hij).symm
    have hp : plRefl k m hm ⟨x, k, j, hij⟩ = ⟨reflSite k m hm true x, k, j, hij⟩ := by
      simp [plRefl]
    rw [hp, BlockMono.plaquetteHolonomy_mk, BlockMono.plaquetteHolonomy_mk]
    simp only [config_pe, θ_pe_self, θ_pe_ne k m hm hj]
    rw [reflSite_shift_self, reflSite_shift_ne k m hm true x hj, reflSite_eq_shift k m hm x]
    exact radius_case1 _ _ _ _
  · by_cases hj : k = j
    · subst hj
      have hi' : i ≠ k := ne_of_lt hij
      have hp : plRefl k m hm ⟨x, i, k, hij⟩ = ⟨reflSite k m hm true x, i, k, hij⟩ := by
        simp [plRefl]
      rw [hp, BlockMono.plaquetteHolonomy_mk, BlockMono.plaquetteHolonomy_mk]
      simp only [config_pe, θ_pe_self, θ_pe_ne k m hm hi']
      rw [reflSite_shift_self, reflSite_shift_ne k m hm true x hi', reflSite_eq_shift k m hm x]
      exact radius_case2 _ _ _ _
    · have hi' : i ≠ k := fun h => hi h.symm
      have hj' : j ≠ k := fun h => hj h.symm
      have hp : plRefl k m hm ⟨x, i, j, hij⟩ = ⟨reflSite k m hm false x, i, j, hij⟩ := by
        simp [plRefl, hi, hj]
      rw [hp, BlockMono.plaquetteHolonomy_mk, BlockMono.plaquetteHolonomy_mk]
      simp only [config_pe, θ_pe_ne k m hm hi', θ_pe_ne k m hm hj']
      rw [reflSite_shift_ne k m hm false x hi', reflSite_shift_ne k m hm false x hj']

/-! ### Closed halves and the factorisation of the Wilson weight -/

/-- The plaquette lies in the closed plus half. -/
def ClosedPlus (p : ConcretePlaquette 4 (2 * L)) : Prop :=
  if k = p.dir1 ∨ k = p.dir2 then inPlus L m (p.site k)
  else m ≤ (p.site k).val ∧ (p.site k).val ≤ m + L

/-- The share of a plaquette attributed to the plus half:
plaquettes inside the reflection planes are shared equally. -/
def plusW (p : ConcretePlaquette 4 (2 * L)) : ℝ :=
  if k = p.dir1 ∨ k = p.dir2 then (if inPlus L m (p.site k) then 1 else 0)
  else if m < (p.site k).val ∧ (p.site k).val < m + L then 1
  else if (p.site k).val = m ∨ (p.site k).val = m + L then 1 / 2 else 0

omit [NeZero L] in
theorem plusW_nonneg (p : ConcretePlaquette 4 (2 * L)) : 0 ≤ plusW k m p := by
  unfold plusW; split_ifs <;> norm_num

omit [NeZero L] in
theorem plusW_le_one (p : ConcretePlaquette 4 (2 * L)) : plusW k m p ≤ 1 := by
  unfold plusW; split_ifs <;> norm_num

omit [NeZero L] in
theorem closedPlus_of_plusW {p : ConcretePlaquette 4 (2 * L)} (h : plusW k m p ≠ 0) :
    ClosedPlus k m p := by
  unfold plusW at h
  unfold ClosedPlus
  split_ifs at h ⊢ <;> first | assumption | omega | exact absurd rfl h

omit [NeZero L] in
theorem plusW_add (p : ConcretePlaquette 4 (2 * L)) :
    plusW k m p + plusW k m (plRefl k m hm p) = 1 := by
  rcases p with ⟨x, i, j, hij⟩
  have hx := (x k).isLt
  by_cases hc : k = i ∨ k = j
  · have hr : (plRefl k m hm ⟨x, i, j, hij⟩).site k = cellRefl L m hm (x k) := by
      simp [plRefl, hc, coordRefl]
    have hpl := cellRefl_plus m hm (x k)
    have hd1 : (plRefl k m hm ⟨x, i, j, hij⟩).dir1 = i := rfl
    have hd2 : (plRefl k m hm ⟨x, i, j, hij⟩).dir2 = j := rfl
    simp only [plusW, hd1, hd2, hc, if_true, hr]
    by_cases hp : inPlus L m (x k)
    · rw [if_pos hp, if_neg (fun h => hpl.mp h hp)]; norm_num
    · rw [if_neg hp, if_pos (hpl.mpr hp)]; norm_num
  · have hr : ((plRefl k m hm ⟨x, i, j, hij⟩).site k).val =
        if (x k).val ≤ 2 * m then 2 * m - (x k).val else 2 * L + 2 * m - (x k).val := by
      simp [plRefl, hc, coordRefl, siteRefl_val]
    have hd : (plRefl k m hm ⟨x, i, j, hij⟩).dir1 = i ∧
        (plRefl k m hm ⟨x, i, j, hij⟩).dir2 = j := ⟨rfl, rfl⟩
    simp only [plusW, hd.1, hd.2, hc, if_false, hr]
    split_ifs <;> first | omega | norm_num

omit [NeZero L] in
private theorem not_plus_refl_self (y : FinBox 4 (2 * L)) (hy : inPlus L m (y k)) :
    ¬ edgePlus k m (edgeRefl k m hm (pe y k)) := by
  simp only [edgePlus, edgeRefl, pe, if_true, decide_true, reflSite_self, coordRefl]
  exact fun h => (cellRefl_plus m hm _).mp h hy

omit [NeZero L] in
private theorem not_plus_refl_ne (y : FinBox 4 (2 * L)) {d : Fin 4} (hd : d ≠ k)
    (hy : m ≤ (y k).val ∧ (y k).val ≤ m + L) :
    ¬ edgePlus k m (edgeRefl k m hm (pe y d)) := by
  have hx := (y k).isLt
  simp only [edgePlus, edgeRefl, pe, hd, if_false, decide_false, reflSite_self, coordRefl,
    Bool.false_eq_true, siteRefl_val]
  split_ifs <;> omega

/-- A plaquette in the closed plus half is not seen from the open minus half. -/
theorem plus_hol (p : ConcretePlaquette 4 (2 * L)) (hp : ClosedPlus k m p) :
    (torusReflection n k m hm).Plus
      (fun X : Links 4 (2 * L) n => plaquetteHolonomy (gaugeConfigEquiv X) p) := by
  intro X Y h
  rcases p with ⟨x, i, j, hij⟩
  have hx := (x k).isLt
  have hpos : 0 < L := NeZero.pos L
  change plaquetteHolonomy (gaugeConfigEquiv X) ⟨x, i, j, hij⟩ =
    plaquetteHolonomy (gaugeConfigEquiv Y) ⟨x, i, j, hij⟩
  rw [BlockMono.plaquetteHolonomy_mk, BlockMono.plaquetteHolonomy_mk]
  simp only [config_pe]
  by_cases hi : k = i
  · subst hi
    have hj : j ≠ k := (ne_of_lt hij).symm
    have hin : inPlus L m (x k) := by simpa [ClosedPlus] using hp
    have hs := shift_self_val x k
    have h1 := h (pe x k) (not_plus_refl_self k m hm x hin)
    have h2 := h (pe (x.shift k) j) (not_plus_refl_ne k m hm _ hj (by
      have := hin.1; have := hin.2; split_ifs at hs <;> omega))
    have h3 := h (pe (x.shift j) k) (not_plus_refl_self k m hm _ (by
      rw [shift_ne _ (Ne.symm hj)]; exact hin))
    have h4 := h (pe x j) (not_plus_refl_ne k m hm _ hj ⟨hin.1, hin.2.le⟩)
    rw [h1, h2, h3, h4]
  · by_cases hj : k = j
    · subst hj
      have hi' : i ≠ k := ne_of_lt hij
      have hin : inPlus L m (x k) := by simpa [ClosedPlus] using hp
      have hs := shift_self_val x k
      have h1 := h (pe x i) (not_plus_refl_ne k m hm _ hi' ⟨hin.1, hin.2.le⟩)
      have h2 := h (pe (x.shift i) k) (not_plus_refl_self k m hm _ (by
        rw [shift_ne _ (Ne.symm hi')]; exact hin))
      have h3 := h (pe (x.shift k) i) (not_plus_refl_ne k m hm _ hi' (by
        have := hin.1; have := hin.2; split_ifs at hs <;> omega))
      have h4 := h (pe x k) (not_plus_refl_self k m hm x hin)
      rw [h1, h2, h3, h4]
    · have hi' : i ≠ k := fun h => hi h.symm
      have hj' : j ≠ k := fun h => hj h.symm
      have hin : m ≤ (x k).val ∧ (x k).val ≤ m + L := by simpa [ClosedPlus, hi, hj] using hp
      have h1 := h (pe x i) (not_plus_refl_ne k m hm _ hi' hin)
      have h2 := h (pe (x.shift i) j) (not_plus_refl_ne k m hm _ hj' (by
        rw [shift_ne _ (Ne.symm hi')]; exact hin))
      have h3 := h (pe (x.shift j) i) (not_plus_refl_ne k m hm _ hi' (by
        rw [shift_ne _ (Ne.symm hj')]; exact hin))
      have h4 := h (pe x j) (not_plus_refl_ne k m hm _ hj' hin)
      rw [h1, h2, h3, h4]

/-- The Boltzmann weight of the closed plus half. -/
def halfWeight (n : ℕ) [NeZero n] (β : ℝ) (X : Links 4 (2 * L) n) : ℝ :=
  Real.exp (-β * ∑ p : ConcretePlaquette 4 (2 * L),
    plusW k m p * defect (plaquetteHolonomy (gaugeConfigEquiv X) p))

theorem defect_hol_refl (X : Links 4 (2 * L) n) (p : ConcretePlaquette 4 (2 * L)) :
    defect (plaquetteHolonomy (gaugeConfigEquiv ((torusReflection n k m hm).θ X)) p) =
      defect (plaquetteHolonomy (gaugeConfigEquiv X) (plRefl k m hm p)) := by
  rw [defect_eq, defect_eq, radius_hol_refl]

/-- The Wilson weight is the product of the weight of the plus half and its mirror image. -/
theorem density_factor (β : ℝ) (X : Links 4 (2 * L) n) :
    density β (gaugeConfigEquiv X) =
      halfWeight k m n β X * halfWeight k m n β ((torusReflection n k m hm).θ X) := by
  have h2 : ∑ p : ConcretePlaquette 4 (2 * L), plusW k m p *
        defect (plaquetteHolonomy (gaugeConfigEquiv ((torusReflection n k m hm).θ X)) p) =
      ∑ p : ConcretePlaquette 4 (2 * L), plusW k m (plRefl k m hm p) *
        defect (plaquetteHolonomy (gaugeConfigEquiv X) p) := by
    simp_rw [defect_hol_refl]
    have := Equiv.sum_comp (Function.Involutive.toPerm (plRefl k m hm) (plRefl_invol k m hm))
      (fun q => plusW k m (plRefl k m hm q) * defect (plaquetteHolonomy (gaugeConfigEquiv X) q))
    simpa only [Function.Involutive.coe_toPerm, plRefl_invol] using this
  unfold halfWeight density
  rw [h2, ← Real.exp_add, ← mul_add, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun p _ => ?_
  rw [← add_mul, plusW_add, one_mul]

theorem plus_halfWeight (β : ℝ) :
    (torusReflection n k m hm).Plus (halfWeight k m n β) := by
  intro X Y h
  have hs : ∑ p : ConcretePlaquette 4 (2 * L),
        plusW k m p * defect (plaquetteHolonomy (gaugeConfigEquiv X) p) =
      ∑ p : ConcretePlaquette 4 (2 * L),
        plusW k m p * defect (plaquetteHolonomy (gaugeConfigEquiv Y) p) := by
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : plusW k m p = 0
    · rw [hp, zero_mul, zero_mul]
    · have e : plaquetteHolonomy (gaugeConfigEquiv X) p =
          plaquetteHolonomy (gaugeConfigEquiv Y) p :=
        plus_hol k m hm p (closedPlus_of_plusW k m hp) X Y h
      rw [e]
  simp only [halfWeight, hs]

theorem measurable_defect_hol (p : ConcretePlaquette 4 (2 * L)) :
    Measurable fun X : Links 4 (2 * L) n => defect (plaquetteHolonomy (gaugeConfigEquiv X) p) := by
  simp_rw [defect_eq]
  exact (((radius_cont.measurable.comp (measurable_plaquetteHolonomy p)).comp
    measurable_gaugeConfigEquiv).pow_const 2).div_const _

theorem measurable_halfWeight (β : ℝ) : Measurable (halfWeight (L := L) k m n β) :=
  Real.measurable_exp.comp (measurable_const.mul
    (Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_defect_hol p)))

theorem halfWeight_pos (β : ℝ) (X : Links 4 (2 * L) n) : 0 < halfWeight k m n β X :=
  Real.exp_pos _

theorem halfWeight_le (β : ℝ) (X : Links 4 (2 * L) n) :
    halfWeight k m n β X ≤
      Real.exp (|β| * (2 * Fintype.card (ConcretePlaquette 4 (2 * L)))) := by
  unfold halfWeight
  rw [Real.exp_le_exp]
  have hS0 : 0 ≤ ∑ p : ConcretePlaquette 4 (2 * L),
      plusW k m p * defect (plaquetteHolonomy (gaugeConfigEquiv X) p) :=
    sum_nonneg fun p _ => mul_nonneg (plusW_nonneg k m p) (defect_nonneg' _)
  have hS2 : ∑ p : ConcretePlaquette 4 (2 * L),
      plusW k m p * defect (plaquetteHolonomy (gaugeConfigEquiv X) p) ≤
      2 * Fintype.card (ConcretePlaquette 4 (2 * L)) := by
    refine (sum_le_sum (g := fun _ => (2 : ℝ)) fun p _ => ?_).trans_eq ?_
    · calc plusW k m p * defect (plaquetteHolonomy (gaugeConfigEquiv X) p)
          ≤ 1 * 2 := mul_le_mul (plusW_le_one k m p) (defect_le_two _) (defect_nonneg' _)
            zero_le_one
        _ = 2 := one_mul 2
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  calc -β * _ ≤ |β| * ∑ p : ConcretePlaquette 4 (2 * L),
        plusW k m p * defect (plaquetteHolonomy (gaugeConfigEquiv X) p) :=
        mul_le_mul_of_nonneg_right (neg_le_abs β) hS0
    _ ≤ _ := mul_le_mul_of_nonneg_left hS2 (abs_nonneg β)

/-! ### Reflection Cauchy–Schwarz for large-plaquette events -/

omit [NeZero n] in
theorem bad_union (δ : ℝ) (S T : Finset (ConcretePlaquette 4 (2 * L))) :
    bad n δ (S ∪ T) = bad n δ S ∩ bad n δ T := by
  ext A
  simp only [bad, Set.mem_setOf_eq, Set.mem_inter_iff, mem_union]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem bad_refl (δ : ℝ) (T : Finset (ConcretePlaquette 4 (2 * L))) (X : Links 4 (2 * L) n) :
    gaugeConfigEquiv ((torusReflection n k m hm).θ X) ∈ bad n δ T ↔
      gaugeConfigEquiv X ∈ bad n δ (T.image (plRefl k m hm)) := by
  simp only [bad, Set.mem_setOf_eq, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, radius_hol_refl]

/-- The half-space observable attached to a family of plaquettes. -/
def halfObs (n : ℕ) [NeZero n] (β δ : ℝ) (S : Finset (ConcretePlaquette 4 (2 * L)))
    (X : Links 4 (2 * L) n) : ℝ :=
  (bad n δ S).indicator 1 (gaugeConfigEquiv X) * halfWeight k m n β X

theorem plus_halfObs (β δ : ℝ) (S : Finset (ConcretePlaquette 4 (2 * L)))
    (hS : ∀ p ∈ S, ClosedPlus k m p) :
    (torusReflection n k m hm).Plus (halfObs k m n β δ S) := by
  intro X Y h
  have hb : gaugeConfigEquiv X ∈ bad n δ S ↔ gaugeConfigEquiv Y ∈ bad n δ S := by
    simp only [bad, Set.mem_setOf_eq]
    refine forall₂_congr fun p hp => ?_
    have e : plaquetteHolonomy (gaugeConfigEquiv X) p = plaquetteHolonomy (gaugeConfigEquiv Y) p :=
      plus_hol k m hm p (hS p hp) X Y h
    rw [e]
  unfold halfObs
  rw [plus_halfWeight k m hm β X Y h]
  by_cases hX : gaugeConfigEquiv X ∈ bad n δ S
  · rw [Set.indicator_of_mem hX, Set.indicator_of_mem (hb.mp hX)]
    rfl
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h => hX (hb.mpr h))]

theorem measurable_halfObs (β δ : ℝ) (S : Finset (ConcretePlaquette 4 (2 * L))) :
    Measurable (halfObs (L := L) k m n β δ S) :=
  ((measurable_one.indicator (measurable_bad δ S)).comp measurable_gaugeConfigEquiv).mul
    (measurable_halfWeight k m β)

theorem halfObs_bound (β δ : ℝ) (S : Finset (ConcretePlaquette 4 (2 * L)))
    (X : Links 4 (2 * L) n) :
    |halfObs k m n β δ S X| ≤
      Real.exp (|β| * (2 * Fintype.card (ConcretePlaquette 4 (2 * L)))) := by
  unfold halfObs
  rw [abs_mul, abs_of_pos (halfWeight_pos k m β X)]
  refine le_trans (mul_le_of_le_one_left (halfWeight_pos k m β X).le ?_) (halfWeight_le k m β X)
  by_cases hX : gaugeConfigEquiv X ∈ bad n δ S
  · rw [Set.indicator_of_mem hX]; simp
  · rw [Set.indicator_of_notMem hX]; simp

/-- The probability of a reflected pair of events as a reflection form. -/
theorem gibbs_bad_refl (β δ : ℝ) (S T : Finset (ConcretePlaquette 4 (2 * L))) :
    (gibbs (2 * L) n β).real (bad n δ (S ∪ T.image (plRefl k m hm))) =
      (∫ X, halfObs k m n β δ S X * halfObs k m n β δ T ((torusReflection n k m hm).θ X)
        ∂productLaw 4 (2 * L) n) /
        (∫ x, density β (gaugeConfigEquiv x) ∂productLaw 4 (2 * L) n) := by
  rw [← integral_indicator_one (measurable_bad δ _), gibbs_integral]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  change (bad n δ (S ∪ T.image (plRefl k m hm))).indicator 1 (gaugeConfigEquiv X) *
    density β (gaugeConfigEquiv X) =
    halfObs k m n β δ S X * halfObs k m n β δ T ((torusReflection n k m hm).θ X)
  unfold halfObs
  rw [density_factor k m hm, bad_union]
  by_cases h1 : gaugeConfigEquiv X ∈ bad n δ S
  · by_cases h2 : gaugeConfigEquiv X ∈ bad n δ (T.image (plRefl k m hm))
    · rw [Set.indicator_of_mem (Set.mem_inter h1 h2), Set.indicator_of_mem h1,
        Set.indicator_of_mem ((bad_refl k m hm δ T X).mpr h2)]
      simp only [Pi.one_apply]; ring
    · rw [Set.indicator_of_notMem (fun h => h2 h.2), Set.indicator_of_mem h1,
        Set.indicator_of_notMem (fun h => h2 ((bad_refl k m hm δ T X).mp h))]
      ring
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem h1]
    ring

/-- **Reflection Cauchy–Schwarz inequality** for the Wilson law on the torus of side
`2 * L`, across the site planes `x_k = m, m + L`, for every real `β`. -/
theorem gibbs_reflection_cs (β δ : ℝ) (S T : Finset (ConcretePlaquette 4 (2 * L)))
    (hS : ∀ p ∈ S, ClosedPlus k m p) (hT : ∀ p ∈ T, ClosedPlus k m p) :
    (gibbs (2 * L) n β).real (bad n δ (S ∪ T.image (plRefl k m hm))) ^ 2 ≤
      (gibbs (2 * L) n β).real (bad n δ (S ∪ S.image (plRefl k m hm))) *
      (gibbs (2 * L) n β).real (bad n δ (T ∪ T.image (plRefl k m hm))) := by
  rw [gibbs_bad_refl, gibbs_bad_refl, gibbs_bad_refl, div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact (torusReflection n k m hm).rp_cs (measurable_halfObs k m β δ S)
    (measurable_halfObs k m β δ T) ⟨_, halfObs_bound k m β δ S⟩ ⟨_, halfObs_bound k m β δ T⟩
    (plus_halfObs k m hm β δ S hS) (plus_halfObs k m hm β δ T hT)

/-- **Reflection positivity** of the Wilson law across site planes, for every real `β`:
the reflection form of a half-space event with its mirror image is nonnegative
before normalisation. -/
theorem wilson_reflection_positive (β δ : ℝ) (S : Finset (ConcretePlaquette 4 (2 * L)))
    (hS : ∀ p ∈ S, ClosedPlus k m p) :
    0 ≤ ∫ X, halfObs k m n β δ S X * halfObs k m n β δ S ((torusReflection n k m hm).θ X)
        ∂productLaw 4 (2 * L) n :=
  (torusReflection n k m hm).rp_nonneg (measurable_halfObs k m β δ S)
    ⟨_, halfObs_bound k m β δ S⟩ (plus_halfObs k m hm β δ S hS)

end YangMills.RG.BalabanCubeBridge

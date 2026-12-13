import Mathlib
import YangMills.RG.ConcreteGaugeRGStep
import YangMills.P8_PhysicalGap.SUN_StateConstruction
import YangMills.ClayCore.WilsonPlaquetteEnergy

/-!
# Block-decimation monotonicity of the Wilson cost for the real `blockMap`

Standalone module; every statement is about the repo's actual `GaugeConfig`,
`plaquetteHolonomy`, `wilsonAction`, `blockMap`, `effectiveMeasure`, `towerMeasure`.

* Part 1 (matrices): exact Hilbert–Schmidt parallelogram identities for four unitaries and
  `unitary_2x2_plaquette_bound`. `hsSq A = Re tr (Aᴴ A) = ∑ |A_ij|²`; the identities carry
  the normalization `1/N` (cost `= ‖U - 1‖²_HS / (2N)`).
* Part 2 (lattice, any group `G`, any conjugation-invariant cost with the 4-fold product
  bound): exact 2x2 factorization `plaquetteHolonomy_blockMap`, local bound, the exact
  tiling bijection `(σ, y) ↦ 2y + σ`, the shift-summed bound `≤ 16 ·`, the expectation
  bound with factor `16 / 2^d`, and the iterated tower.
* Part 3 (`SU(N_c)`, normalized Wilson cost): the `d = 4` monotonicity theorems.

No `sorry`, no custom axioms.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false

namespace YangMills.RG.BlockMono

section MatrixPart

variable {n : ℕ}

/-- Hilbert–Schmidt (Frobenius) norm squared. -/
noncomputable def hsSq (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := (Matrix.trace (Aᴴ * A)).re

theorem hsSq_eq_sum (A : Matrix (Fin n) (Fin n) ℂ) :
    hsSq A = ∑ i, ∑ j, ‖A j i‖ ^ 2 := by
  unfold hsSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

theorem hsSq_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hsSq A := by
  rw [hsSq_eq_sum]; positivity

theorem hsSq_parallelogram (u v : Matrix (Fin n) (Fin n) ℂ) :
    hsSq (u + v) + hsSq (u - v) = 2 * hsSq u + 2 * hsSq v := by
  unfold hsSq
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Complex.add_re,
    Complex.sub_re]
  ring

/-- normalized Wilson cost on matrices -/
noncomputable def costM (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := 1 - (Matrix.trace A).re / (n : ℝ)

theorem hsSq_sub_of_unitary [NeZero n] {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    hsSq (U - V) = 2 * (n : ℝ) * costM (U * Vᴴ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have h1 : (Matrix.trace (Uᴴ * V)).re = (Matrix.trace (U * Vᴴ)).re := by
    have : Uᴴ * V = (Vᴴ * U)ᴴ := by simp
    rw [this, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
    simp
  have h2 : (Matrix.trace (Vᴴ * U)).re = (Matrix.trace (U * Vᴴ)).re := by
    rw [Matrix.trace_mul_comm]
  unfold hsSq costM
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re, hU', hV', h1, h2, Matrix.trace_one, Fintype.card_fin]
  simp
  field_simp
  ring


theorem hsSq_two_smul_sub (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    hsSq (2 • X - Y - Z) = 2 * hsSq (X - Z) + 2 * hsSq (X - Y) - hsSq (Y - Z) := by
  have h := hsSq_parallelogram (X - Z) (X - Y)
  have e1 : (X - Z) + (X - Y) = 2 • X - Y - Z := by rw [two_smul]; abel
  have e2 : (X - Z) - (X - Y) = Y - Z := by abel
  rw [e1, e2] at h
  linarith

variable [NeZero n]

/-- The normalized Wilson plaquette cost `1 - Re tr U / N` on `U(N)`. -/
noncomputable def cost (U : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  1 - (Matrix.trace (U : Matrix (Fin n) (Fin n) ℂ)).re / (n : ℝ)

theorem cost_eq_costM (U : Matrix.unitaryGroup (Fin n) ℂ) : cost U = costM U.1 := rfl

theorem cost_inv (U : Matrix.unitaryGroup (Fin n) ℂ) : cost U⁻¹ = cost U := by
  unfold cost
  have : ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (U.1)ᴴ := rfl
  rw [this, Matrix.trace_conjTranspose]
  simp

theorem cost_mul_comm (U V : Matrix.unitaryGroup (Fin n) ℂ) : cost (U * V) = cost (V * U) := by
  unfold cost
  have h1 : ((U * V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = U.1 * V.1 := rfl
  have h2 : ((V * U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = V.1 * U.1 := rfl
  rw [h1, h2, Matrix.trace_mul_comm]

theorem cost_conj (g x : Matrix.unitaryGroup (Fin n) ℂ) : cost (g * x * g⁻¹) = cost x := by
  rw [cost_mul_comm]; simp

/-- `‖U - V‖_HS² = 2N · cost (U V⁻¹)` for unitaries. -/
theorem hsSq_sub_unitary (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    hsSq ((U : Matrix (Fin n) (Fin n) ℂ) - (V : Matrix (Fin n) (Fin n) ℂ)) = 2 * (n : ℝ) * cost (U * V⁻¹) :=
  hsSq_sub_of_unitary U.2 V.2

theorem hsSq_sub_one_unitary (U : Matrix.unitaryGroup (Fin n) ℂ) :
    hsSq ((U : Matrix (Fin n) (Fin n) ℂ) - 1) = 2 * (n : ℝ) * cost U := by
  have := hsSq_sub_unitary U 1
  simpa using this

theorem cost_nonneg (U : Matrix.unitaryGroup (Fin n) ℂ) : 0 ≤ cost U := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h := hsSq_nonneg ((U : Matrix (Fin n) (Fin n) ℂ) - 1)
  rw [hsSq_sub_one_unitary] at h
  by_contra hc
  push_neg at hc
  nlinarith

theorem cost_le_two (U : Matrix.unitaryGroup (Fin n) ℂ) : cost U ≤ 2 := by
  have h := cost_nonneg (-U)
  unfold cost at h ⊢
  have e : ((-U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = -U.1 := rfl
  rw [e, Matrix.trace_neg, Complex.neg_re, neg_div] at h
  linarith

/-- **Exact Hilbert–Schmidt parallelogram identity I** (HS norm normalized by `1/N`). -/
theorem unitary_2x2_parallelogram_S2 (a b c d : Matrix.unitaryGroup (Fin n) ℂ) :
    (cost (a * b) + cost (a * b * d⁻¹ * c⁻¹) + cost c + cost d) - cost (c * d)
      = (1 / 4) * ((hsSq (2 • ((a * b : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
              - ((c * d : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1)
          + hsSq (2 • (c : Matrix (Fin n) (Fin n) ℂ)
              - ((c * d : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1))
          / (n : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hsSq_two_smul_sub, hsSq_two_smul_sub, hsSq_sub_one_unitary, hsSq_sub_one_unitary,
    hsSq_sub_one_unitary, hsSq_sub_unitary, hsSq_sub_unitary]
  have e1 : a * b * (c * d)⁻¹ = a * b * d⁻¹ * c⁻¹ := by group
  have e2 : cost (c * (c * d)⁻¹) = cost d := by
    have : c * (c * d)⁻¹ = c * d⁻¹ * c⁻¹ := by group
    rw [this, cost_conj, cost_inv]
  rw [e1, e2]
  field_simp
  ring

/-- **Exact Hilbert–Schmidt parallelogram identity II** (HS norm normalized by `1/N`). -/
theorem unitary_2x2_parallelogram_S1 (a b c d : Matrix.unitaryGroup (Fin n) ℂ) :
    4 * (cost a + cost b + cost (a * c⁻¹) + cost (b * d⁻¹)) - cost (c * d)
      = ((1 / 2) * hsSq (2 • (c : Matrix (Fin n) (Fin n) ℂ)
              - ((c * d : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1)
          + hsSq (2 • (a : Matrix (Fin n) (Fin n) ℂ) - (c : Matrix (Fin n) (Fin n) ℂ) - 1)
          + hsSq (2 • (b : Matrix (Fin n) (Fin n) ℂ) - (d : Matrix (Fin n) (Fin n) ℂ) - 1)) / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hsSq_two_smul_sub, hsSq_two_smul_sub, hsSq_two_smul_sub, hsSq_sub_one_unitary,
    hsSq_sub_one_unitary, hsSq_sub_one_unitary, hsSq_sub_one_unitary, hsSq_sub_one_unitary,
    hsSq_sub_unitary, hsSq_sub_unitary, hsSq_sub_unitary]
  have e2 : cost (c * (c * d)⁻¹) = cost d := by
    have : c * (c * d)⁻¹ = c * d⁻¹ * c⁻¹ := by group
    rw [this, cost_conj, cost_inv]
  rw [e2]
  field_simp
  ring

/-- **Unitary 2x2 plaquette bound.** -/
theorem unitary_2x2_plaquette_bound (a b c d : Matrix.unitaryGroup (Fin n) ℂ) :
    cost (c * d) ≤ 4 * (cost a + cost b + cost (a * c⁻¹) + cost (b * d⁻¹)) ∧
    cost (c * d) ≤ cost (a * b) + cost (a * b * d⁻¹ * c⁻¹) + cost c + cost d := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  constructor
  · have h := unitary_2x2_parallelogram_S1 a b c d
    have hpos : 0 ≤ ((1 / 2) * hsSq (2 • (c : Matrix (Fin n) (Fin n) ℂ)
              - ((c * d : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1)
          + hsSq (2 • (a : Matrix (Fin n) (Fin n) ℂ) - (c : Matrix (Fin n) (Fin n) ℂ) - 1)
          + hsSq (2 • (b : Matrix (Fin n) (Fin n) ℂ) - (d : Matrix (Fin n) (Fin n) ℂ) - 1)) / (n : ℝ) := by
      have := hsSq_nonneg (2 • (c : Matrix (Fin n) (Fin n) ℂ)
              - ((c * d : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1)
      have := hsSq_nonneg (2 • (a : Matrix (Fin n) (Fin n) ℂ) - (c : Matrix (Fin n) (Fin n) ℂ) - 1)
      have := hsSq_nonneg (2 • (b : Matrix (Fin n) (Fin n) ℂ) - (d : Matrix (Fin n) (Fin n) ℂ) - 1)
      positivity
    linarith
  · have h := unitary_2x2_parallelogram_S2 a b c d
    have hpos : 0 ≤ (1 / 4) * ((hsSq (2 • ((a * b : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
              - ((c * d : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1)
          + hsSq (2 • (c : Matrix (Fin n) (Fin n) ℂ)
              - ((c * d : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1))
          / (n : ℝ)) := by
      have := hsSq_nonneg (2 • ((a * b : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
              - ((c * d : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1)
      have := hsSq_nonneg (2 • (c : Matrix (Fin n) (Fin n) ℂ)
              - ((c * d : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1)
      positivity
    linarith

/-- Four-fold product bound: `cost (p₁p₂p₃p₄) ≤ 4 Σ cost pᵢ`. -/
theorem cost_mul4_le (p₁ p₂ p₃ p₄ : Matrix.unitaryGroup (Fin n) ℂ) :
    cost (p₁ * p₂ * p₃ * p₄) ≤ 4 * (cost p₁ + cost p₂ + cost p₃ + cost p₄) := by
  have h := (unitary_2x2_plaquette_bound p₁ p₄ (p₁ * p₂) (p₃ * p₄)).1
  have e1 : p₁ * (p₁ * p₂)⁻¹ = p₁ * p₂⁻¹ * p₁⁻¹ := by group
  have e2 : p₄ * (p₃ * p₄)⁻¹ = p₃⁻¹ := by group
  have e3 : p₁ * p₂ * (p₃ * p₄) = p₁ * p₂ * p₃ * p₄ := by group
  rw [e1, e2, e3, cost_conj, cost_inv, cost_inv] at h
  linarith

end MatrixPart

/-! ## Part 2 — the real `blockMap`, `plaquetteHolonomy`, `wilsonAction` -/

open YangMills MeasureTheory GaugeConfig

section Lattice

variable {d : ℕ} [NeZero d] {G : Type*} [Group G] [MeasurableSpace G]

/-! ### Geometry: shifts, translations, plaquette normal form -/

theorem FinBox.shift_add {N : ℕ} [NeZero N] (x v : FinBox d N) (i : Fin d) :
    x.shift i + v = (x + v).shift i := by
  funext k
  by_cases hk : k = i
  · subst hk
    apply Fin.ext
    simp only [FinBox.shift, Pi.add_apply, Fin.val_add, if_true]
    rw [Nat.mod_add_mod, Nat.mod_add_mod, add_right_comm]
  · simp [FinBox.shift, hk]

/-- Normal form of a plaquette holonomy in positive-edge variables. -/
theorem plaquetteHolonomy_mk {N : ℕ} [NeZero N] (U : GaugeConfig d N G)
    (s : FinBox d N) (i j : Fin d) (h : i < j) :
    plaquetteHolonomy U (⟨s, i, j, h⟩ : ConcretePlaquette d N)
      = U (⟨s, i, true⟩ : ConcreteEdge d N) * U (⟨s.shift i, j, true⟩ : ConcreteEdge d N)
        * (U (⟨s.shift j, i, true⟩ : ConcreteEdge d N))⁻¹
        * (U (⟨s, j, true⟩ : ConcreteEdge d N))⁻¹ := by
  have h3 := config_apply_neg U ⟨s.shift j, i, false⟩ rfl
  have h4 := config_apply_neg U ⟨s, j, false⟩ rfl
  show U (⟨s, i, true⟩ : ConcreteEdge d N) * U (⟨s.shift i, j, true⟩ : ConcreteEdge d N)
        * U (⟨s.shift j, i, false⟩ : ConcreteEdge d N)
        * U (⟨s, j, false⟩ : ConcreteEdge d N) = _
  rw [h3, h4]

/-- The plaquette in the plane of `p` based at an arbitrary site. -/
def plaqAt {N M : ℕ} (x : FinBox d N) (p : ConcretePlaquette d M) : ConcretePlaquette d N :=
  ⟨x, p.dir1, p.dir2, p.hlt⟩

/-- The four fine plaquettes tiling the coarse plaquette `p`. -/
def fineP00 {M : ℕ} [NeZero M] (p : ConcretePlaquette d M) : ConcretePlaquette d (2 * M) :=
  plaqAt (coarseSiteEmbed p.site) p
def fineP10 {M : ℕ} [NeZero M] (p : ConcretePlaquette d M) : ConcretePlaquette d (2 * M) :=
  plaqAt ((coarseSiteEmbed p.site).shift p.dir1) p
def fineP01 {M : ℕ} [NeZero M] (p : ConcretePlaquette d M) : ConcretePlaquette d (2 * M) :=
  plaqAt ((coarseSiteEmbed p.site).shift p.dir2) p
def fineP11 {M : ℕ} [NeZero M] (p : ConcretePlaquette d M) : ConcretePlaquette d (2 * M) :=
  plaqAt (((coarseSiteEmbed p.site).shift p.dir1).shift p.dir2) p

/-- **Exact 2x2 factorization of the coarse plaquette holonomy of the real `blockMap`.** -/
theorem plaquetteHolonomy_blockMap (M : ℕ) [NeZero M] (U : GaugeConfig d (2 * M) G)
    (p : ConcretePlaquette d M) :
    let x := coarseSiteEmbed p.site
    let g₁ : G := U (⟨x, p.dir1, true⟩ : ConcreteEdge d (2 * M))
    let g₂ : G := g₁ * U (⟨x.shift p.dir1, p.dir2, true⟩ : ConcreteEdge d (2 * M))
    let g₃ : G := g₂ * (U (⟨x.shift p.dir2, p.dir1, true⟩ : ConcreteEdge d (2 * M)))⁻¹
    plaquetteHolonomy (blockMap M U) p
      = (g₁ * plaquetteHolonomy U (fineP10 p) * g₁⁻¹)
        * (g₂ * plaquetteHolonomy U (fineP11 p) * g₂⁻¹)
        * (g₃ * plaquetteHolonomy U (fineP01 p) * g₃⁻¹)
        * plaquetteHolonomy U (fineP00 p) := by
  obtain ⟨y, i, j, h⟩ := p
  intro x g₁ g₂ g₃
  have hne : i ≠ j := Fin.ne_of_lt h
  have e1 : (x.shift j).shift i = (x.shift i).shift j := (FinBox.shift_comm x i j hne).symm
  have e2 : ((x.shift i).shift j).shift i = ((x.shift i).shift i).shift j :=
    (FinBox.shift_comm (x.shift i) i j hne).symm
  have e3 : ((x.shift j).shift j).shift i = ((x.shift i).shift j).shift j := by
    rw [← FinBox.shift_comm (x.shift j) i j hne, e1]
  rw [plaquetteHolonomy_mk (blockMap M U), blockMap_apply_pos, blockMap_apply_pos,
    blockMap_apply_pos, blockMap_apply_pos]
  simp only [fineEdgeA, fineEdgeB, coarseSiteEmbed_shift, fineP00, fineP10, fineP01, fineP11,
    plaqAt, plaquetteHolonomy_mk U]
  simp only [g₁, g₂, g₃, x, e1, e2, e3]
  group

/-- **Deterministic local 2x2 bound** for any conjugation-invariant cost satisfying the
four-fold product bound. -/
theorem cost_plaquetteHolonomy_blockMap_le {c : G → ℝ} (hconj : ConjInvariant c)
    (hquad : ∀ p₁ p₂ p₃ p₄ : G, c (p₁ * p₂ * p₃ * p₄) ≤ 4 * (c p₁ + c p₂ + c p₃ + c p₄))
    (M : ℕ) [NeZero M] (U : GaugeConfig d (2 * M) G) (p : ConcretePlaquette d M) :
    c (plaquetteHolonomy (blockMap M U) p)
      ≤ 4 * (c (plaquetteHolonomy U (fineP00 p)) + c (plaquetteHolonomy U (fineP10 p))
          + c (plaquetteHolonomy U (fineP01 p)) + c (plaquetteHolonomy U (fineP11 p))) := by
  have h := plaquetteHolonomy_blockMap M U p
  simp only at h
  rw [h]
  refine (hquad _ _ _ _).trans ?_
  rw [hconj, hconj, hconj]
  linarith


/-! ### Lattice translations -/

/-- Translation of a gauge configuration by a lattice vector `v`. -/
def shiftConfig {N : ℕ} [NeZero N] (v : FinBox d N) (U : GaugeConfig d N G) :
    GaugeConfig d N G where
  toFun := fun e : ConcreteEdge d N => U (⟨e.source + v, e.dir, e.sign⟩ : ConcreteEdge d N)
  map_reverse := fun e : ConcreteEdge d N =>
    U.map_reverse (⟨e.source + v, e.dir, e.sign⟩ : ConcreteEdge d N)

theorem shiftConfig_apply {N : ℕ} [NeZero N] (v : FinBox d N) (U : GaugeConfig d N G)
    (s : FinBox d N) (i : Fin d) (b : Bool) :
    shiftConfig v U (⟨s, i, b⟩ : ConcreteEdge d N) = U (⟨s + v, i, b⟩ : ConcreteEdge d N) := rfl

theorem plaquetteHolonomy_shiftConfig {N : ℕ} [NeZero N] (v : FinBox d N)
    (U : GaugeConfig d N G) (s : FinBox d N) (i j : Fin d) (h : i < j) :
    plaquetteHolonomy (shiftConfig v U) (⟨s, i, j, h⟩ : ConcretePlaquette d N)
      = plaquetteHolonomy U (⟨s + v, i, j, h⟩ : ConcretePlaquette d N) := by
  rw [plaquetteHolonomy_mk, plaquetteHolonomy_mk]
  simp only [shiftConfig_apply, FinBox.shift_add]

theorem coarseSiteEmbed_add {M : ℕ} [NeZero M] (y w : FinBox d M) :
    coarseSiteEmbed (d := d) (y + w) = coarseSiteEmbed y + coarseSiteEmbed w := by
  funext k
  apply Fin.ext
  simp only [coarseSiteEmbed, Pi.add_apply, Fin.val_add]
  rw [← Nat.mul_add, Nat.mul_mod_mul_left]

/-- **`blockMap` intertwines coarse translations with (even) fine translations.** -/
theorem blockMap_shiftConfig (M : ℕ) [NeZero M] (w : FinBox d M)
    (U : GaugeConfig d (2 * M) G) :
    blockMap M (shiftConfig (coarseSiteEmbed w) U) = shiftConfig w (blockMap M U) := by
  have hpos : ∀ (y : FinBox d M) (i : Fin d),
      blockMap M (shiftConfig (coarseSiteEmbed w) U) ⟨y, i, true⟩
        = shiftConfig w (blockMap M U) ⟨y, i, true⟩ := by
    intro y i
    rw [blockMap_apply_pos]
    show U (⟨coarseSiteEmbed y + coarseSiteEmbed w, i, true⟩ : ConcreteEdge d (2 * M))
        * U (⟨(coarseSiteEmbed y).shift i + coarseSiteEmbed w, i, true⟩ : ConcreteEdge d (2 * M))
      = blockMap M U ⟨y + w, i, true⟩
    rw [blockMap_apply_pos]
    simp only [fineEdgeA, fineEdgeB, coarseSiteEmbed_add, FinBox.shift_add]
  apply GaugeConfig.ext'
  intro e
  obtain ⟨y, i, s⟩ := e
  cases s
  · rw [config_apply_neg _ ⟨y, i, false⟩ rfl, config_apply_neg _ ⟨y, i, false⟩ rfl]
    exact congrArg Inv.inv (hpos y i)
  · exact hpos y i

/-! ### Re-indexing the plaquette sum -/

/-- Oriented coordinate planes `i < j`. -/
abbrev Plane (d : ℕ) := {ij : Fin d × Fin d // ij.1 < ij.2}

def plaqEquiv (N : ℕ) : ConcretePlaquette d N ≃ FinBox d N × Plane d where
  toFun p := (p.site, ⟨(p.dir1, p.dir2), p.hlt⟩)
  invFun q := ⟨q.1, q.2.1.1, q.2.1.2, q.2.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by rfl

theorem sum_plaquette {N : ℕ} (f : ConcretePlaquette d N → ℝ) :
    ∑ p, f p = ∑ π : Plane d, ∑ x : FinBox d N, f ⟨x, π.1.1, π.1.2, π.2⟩ := by
  rw [Fintype.sum_equiv (plaqEquiv N) f
    (fun q : FinBox d N × Plane d => f ⟨q.1, q.2.1.1, q.2.1.2, q.2.2⟩) (fun p => by cases p; rfl),
    Fintype.sum_prod_type, Finset.sum_comm]

theorem wilsonAction_eq_sum {N : ℕ} [NeZero N] (c : G → ℝ) (U : GaugeConfig d N G) :
    wilsonAction c U
      = ∑ π : Plane d, ∑ x : FinBox d N,
          c (plaquetteHolonomy U (⟨x, π.1.1, π.1.2, π.2⟩ : ConcretePlaquette d N)) :=
  sum_plaquette (fun p : ConcretePlaquette d N => c (plaquetteHolonomy U p))

/-! ### The `2^d` sublattice shifts -/

/-- The fine lattice vector of a parity vector `σ : Fin d → ZMod 2`. -/
def sigVec (M : ℕ) [NeZero M] (σ : Fin d → ZMod 2) : FinBox d (2 * M) :=
  fun k => ⟨(σ k).val, by
    have h1 := ZMod.val_lt (σ k)
    have h2 := NeZero.pos M
    omega⟩

theorem embed_add_sigVec_val {M : ℕ} [NeZero M] (y : FinBox d M) (σ : Fin d → ZMod 2)
    (k : Fin d) :
    ((coarseSiteEmbed y + sigVec M σ) k).val = 2 * (y k).val + (σ k).val := by
  have h1 := ZMod.val_lt (σ k)
  have h2 := (y k).isLt
  simp only [coarseSiteEmbed, sigVec, Pi.add_apply, Fin.val_add]
  exact Nat.mod_eq_of_lt (by omega)

/-- **Exact tiling:** `(σ, y) ↦ 2y + σ` is a bijection onto the fine torus. -/
theorem embed_add_sigVec_bijective (M : ℕ) [NeZero M] :
    Function.Bijective (fun q : (Fin d → ZMod 2) × FinBox d M =>
      coarseSiteEmbed q.2 + sigVec M q.1) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨σ, y⟩ ⟨σ', y'⟩ h
    have hk : ∀ k, 2 * (y k).val + (σ k).val = 2 * (y' k).val + (σ' k).val := by
      intro k
      have := congrArg (fun z : FinBox d (2 * M) => (z k).val) h
      simpa only [embed_add_sigVec_val] using this
    have hσ : ∀ k, (σ k).val < 2 := fun k => ZMod.val_lt (σ k)
    have hσ' : ∀ k, (σ' k).val < 2 := fun k => ZMod.val_lt (σ' k)
    refine Prod.ext (funext fun k => ZMod.val_injective 2 ?_) (funext fun k => Fin.ext ?_)
    · have := hk k; have := hσ k; have := hσ' k
      show (σ k).val = (σ' k).val
      omega
    · have := hk k; have := hσ k; have := hσ' k
      show (y k).val = (y' k).val
      omega
  · simp [Fintype.card_prod, ZMod.card, mul_pow]

theorem sum_embed_add_sigVec (M : ℕ) [NeZero M] (f : FinBox d (2 * M) → ℝ) :
    ∑ σ : Fin d → ZMod 2, ∑ y : FinBox d M, f (coarseSiteEmbed y + sigVec M σ) = ∑ x, f x := by
  rw [← Fintype.sum_prod_type']
  exact (embed_add_sigVec_bijective (d := d) M).sum_comp f

/-- **Deterministic shift-summed bound (any dimension `d`)**: the Wilson cost of the real
`blockMap`, summed over all `2^d` sublattice shifts, is at most `16` times the fine cost. -/
theorem sum_shift_wilsonAction_blockMap_le {c : G → ℝ} (hconj : ConjInvariant c)
    (hquad : ∀ p₁ p₂ p₃ p₄ : G, c (p₁ * p₂ * p₃ * p₄) ≤ 4 * (c p₁ + c p₂ + c p₃ + c p₄))
    (M : ℕ) [NeZero M] (U : GaugeConfig d (2 * M) G) :
    ∑ σ : Fin d → ZMod 2, wilsonAction c (blockMap M (shiftConfig (sigVec M σ) U))
      ≤ 16 * wilsonAction c U := by
  set F : Plane d → FinBox d (2 * M) → ℝ := fun π x =>
    c (plaquetteHolonomy U (⟨x, π.1.1, π.1.2, π.2⟩ : ConcretePlaquette d (2 * M))) with hF
  set T : Plane d → FinBox d (2 * M) → ℝ := fun π x =>
    F π x + F π (x.shift π.1.1) + F π (x.shift π.1.2) + F π ((x.shift π.1.1).shift π.1.2)
    with hT
  have hlocal : ∀ (σ : Fin d → ZMod 2) (π : Plane d) (y : FinBox d M),
      c (plaquetteHolonomy (blockMap M (shiftConfig (sigVec M σ) U))
          (⟨y, π.1.1, π.1.2, π.2⟩ : ConcretePlaquette d M))
        ≤ 4 * T π (coarseSiteEmbed y + sigVec M σ) := by
    intro σ π y
    have h := cost_plaquetteHolonomy_blockMap_le hconj hquad M (shiftConfig (sigVec M σ) U)
      (⟨y, π.1.1, π.1.2, π.2⟩ : ConcretePlaquette d M)
    simp only [fineP00, fineP10, fineP01, fineP11, plaqAt, plaquetteHolonomy_shiftConfig,
      FinBox.shift_add] at h
    exact h
  have hT4 : ∀ π : Plane d, ∑ x, T π x = 4 * ∑ x, F π x := by
    intro π
    simp only [hT, Finset.sum_add_distrib]
    rw [FinBox.sum_shift (fun z => F π (z.shift π.1.2)) π.1.1,
      FinBox.sum_shift (F π) π.1.1, FinBox.sum_shift (F π) π.1.2]
    ring
  calc ∑ σ : Fin d → ZMod 2, wilsonAction c (blockMap M (shiftConfig (sigVec M σ) U))
      = ∑ σ : Fin d → ZMod 2, ∑ π : Plane d, ∑ y : FinBox d M,
          c (plaquetteHolonomy (blockMap M (shiftConfig (sigVec M σ) U))
            (⟨y, π.1.1, π.1.2, π.2⟩ : ConcretePlaquette d M)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [wilsonAction_eq_sum]
    _ ≤ ∑ σ : Fin d → ZMod 2, ∑ π : Plane d, ∑ y : FinBox d M,
          4 * T π (coarseSiteEmbed y + sigVec M σ) :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun π _ =>
          Finset.sum_le_sum fun y _ => hlocal σ π y
    _ = ∑ π : Plane d, 4 * ∑ σ : Fin d → ZMod 2, ∑ y : FinBox d M,
          T π (coarseSiteEmbed y + sigVec M σ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        simp only [Finset.mul_sum]
    _ = ∑ π : Plane d, 4 * (4 * ∑ x, F π x) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [sum_embed_add_sigVec M (T π), hT4]
    _ = 16 * wilsonAction c U := by
        rw [wilsonAction_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        ring


/-! ### Translation-invariant measures -/

theorem measurable_shiftConfig {N : ℕ} [NeZero N] (v : FinBox d N) :
    Measurable (shiftConfig (G := G) v) := by
  refine ((gaugeConfigMEquiv (d := d) (N := N) (G := G)).symm.measurableEmbedding.measurable_comp_iff
    (f := shiftConfig (G := G) v)).mp ?_
  refine measurable_pi_lambda _ fun e => ?_
  exact measurable_config_apply_pos
    (⟨e.1.source + v, e.1.dir, e.1.sign⟩ : ConcreteEdge d N) e.2

/-- A measure on gauge configurations invariant under all lattice translations. -/
def TranslationInvariant {N : ℕ} [NeZero N] (μ : Measure (GaugeConfig d N G)) : Prop :=
  ∀ v : FinBox d N, Measure.map (shiftConfig v) μ = μ

/-- The pushforward of a translation-invariant measure under the real `blockMap`
(`effectiveMeasure`) is translation invariant on the coarse lattice. -/
theorem TranslationInvariant.effectiveMeasure [MeasurableMul₂ G] {M : ℕ} [NeZero M]
    {μ : Measure (GaugeConfig d (2 * M) G)} (hμ : TranslationInvariant μ) :
    TranslationInvariant (effectiveMeasure M μ) := by
  intro w
  have hcomp : shiftConfig w ∘ blockMap (d := d) (G := G) M
      = blockMap M ∘ shiftConfig (coarseSiteEmbed w) := by
    funext U
    exact (blockMap_shiftConfig M w U).symm
  unfold YangMills.RG.effectiveMeasure
  rw [Measure.map_map (measurable_shiftConfig w) (measurable_blockMap M), hcomp,
    ← Measure.map_map (measurable_blockMap M) (measurable_shiftConfig _), hμ]

/-- The trivial configuration (all links `1`). -/
def trivialConfig (N : ℕ) [NeZero N] : GaugeConfig d N G :=
  ⟨fun _ => 1, fun _ => by simp⟩

/-- Non-vacuity of `TranslationInvariant` (degenerate witness: the Dirac mass at the
trivial configuration). -/
theorem translationInvariant_dirac_trivialConfig (N : ℕ) [NeZero N] :
    TranslationInvariant (Measure.dirac (trivialConfig (d := d) (G := G) N)) := by
  intro v
  have h := Measure.map_dirac' (measurable_shiftConfig (G := G) v) (trivialConfig (d := d) N)
  have e : shiftConfig v (trivialConfig (d := d) (G := G) N) = trivialConfig N := rfl
  rw [e] at h
  exact h

variable [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_wilsonAction {N : ℕ} [NeZero N] {c : G → ℝ} (hc : Measurable c) :
    Measurable (fun U : GaugeConfig d N G => wilsonAction c U) := by
  show Measurable (fun U : GaugeConfig d N G =>
    ∑ p : ConcretePlaquette d N, c (plaquetteHolonomy U p))
  exact Finset.measurable_sum (Finset.univ : Finset (ConcretePlaquette d N))
    fun p _ => hc.comp (measurable_plaquetteHolonomy p)

theorem integrable_wilsonAction_comp {N : ℕ} [NeZero N] {c : G → ℝ} (hc : Measurable c)
    {B : ℝ} (hB : ∀ g, |c g| ≤ B) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → GaugeConfig d N G} (hf : Measurable f) :
    Integrable (fun a => wilsonAction c (f a)) μ := by
  show Integrable (fun a => ∑ p : ConcretePlaquette d N, c (plaquetteHolonomy (f a) p)) μ
  refine integrable_finset_sum _ fun p _ => ?_
  refine Integrable.of_bound
    ((hc.comp ((measurable_plaquetteHolonomy p).comp hf)).aestronglyMeasurable) B
    (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs]
  exact hB _

/-- **Expectation bound, any dimension `d`**: for any translation-invariant probability
measure, `2^d · E[S(blockMap U)] ≤ 16 · E[S(U)]`. -/
theorem two_pow_mul_integral_wilsonAction_blockMap_le {c : G → ℝ} (hconj : ConjInvariant c)
    (hquad : ∀ p₁ p₂ p₃ p₄ : G, c (p₁ * p₂ * p₃ * p₄) ≤ 4 * (c p₁ + c p₂ + c p₃ + c p₄))
    (hc : Measurable c) {B : ℝ} (hB : ∀ g, |c g| ≤ B)
    (M : ℕ) [NeZero M] (μ : Measure (GaugeConfig d (2 * M) G)) [IsProbabilityMeasure μ]
    (hμ : TranslationInvariant μ) :
    (2 : ℝ) ^ d * ∫ U, wilsonAction c (blockMap M U) ∂μ ≤ 16 * ∫ U, wilsonAction c U ∂μ := by
  have hmeasB : Measurable (fun U : GaugeConfig d (2 * M) G => wilsonAction c (blockMap M U)) :=
    (measurable_wilsonAction hc).comp (measurable_blockMap M)
  have hshift : ∀ σ : Fin d → ZMod 2,
      ∫ U, wilsonAction c (blockMap M (shiftConfig (sigVec M σ) U)) ∂μ
        = ∫ U, wilsonAction c (blockMap M U) ∂μ := by
    intro σ
    have h := MeasureTheory.integral_map (μ := μ)
      (measurable_shiftConfig (G := G) (sigVec M σ)).aemeasurable
      (f := fun U => wilsonAction c (blockMap M U)) hmeasB.aestronglyMeasurable
    rw [hμ] at h
    exact h.symm
  have hsum : ∑ σ : Fin d → ZMod 2,
      ∫ U, wilsonAction c (blockMap M (shiftConfig (sigVec M σ) U)) ∂μ
        = (2 : ℝ) ^ d * ∫ U, wilsonAction c (blockMap M U) ∂μ := by
    simp only [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [ZMod.card]
  have hint : ∫ U, ∑ σ : Fin d → ZMod 2,
        wilsonAction c (blockMap M (shiftConfig (sigVec M σ) U)) ∂μ
      = ∑ σ : Fin d → ZMod 2,
        ∫ U, wilsonAction c (blockMap M (shiftConfig (sigVec M σ) U)) ∂μ :=
    MeasureTheory.integral_finset_sum _ (fun σ _ =>
      integrable_wilsonAction_comp hc hB μ
        ((measurable_blockMap M).comp (measurable_shiftConfig (sigVec M σ))))
  rw [← hsum, ← hint, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono
    (integrable_finset_sum _ fun σ _ => integrable_wilsonAction_comp hc hB μ
      ((measurable_blockMap M).comp (measurable_shiftConfig (sigVec M σ))))
    ((integrable_wilsonAction_comp hc hB μ measurable_id).const_mul 16) ?_
  intro U
  exact sum_shift_wilsonAction_blockMap_le hconj hquad M U

/-- One-step contraction factor `16 / 2^d = 2^(4-d)`. -/
theorem integral_wilsonAction_blockMap_le {c : G → ℝ} (hconj : ConjInvariant c)
    (hquad : ∀ p₁ p₂ p₃ p₄ : G, c (p₁ * p₂ * p₃ * p₄) ≤ 4 * (c p₁ + c p₂ + c p₃ + c p₄))
    (hc : Measurable c) {B : ℝ} (hB : ∀ g, |c g| ≤ B)
    (M : ℕ) [NeZero M] (μ : Measure (GaugeConfig d (2 * M) G)) [IsProbabilityMeasure μ]
    (hμ : TranslationInvariant μ) :
    ∫ U, wilsonAction c (blockMap M U) ∂μ ≤ (16 / (2 : ℝ) ^ d) * ∫ U, wilsonAction c U ∂μ := by
  have h := two_pow_mul_integral_wilsonAction_blockMap_le hconj hquad hc hB M μ hμ
  have hpos : (0 : ℝ) < 2 ^ d := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- Hypothesis-explicit form of `integral_wilsonAction_blockMap_le`. -/
theorem integral_wilsonAction_blockMap_le' {c : G → ℝ} (hconj : ConjInvariant c)
    (hquad : ∀ p₁ p₂ p₃ p₄ : G, c (p₁ * p₂ * p₃ * p₄) ≤ 4 * (c p₁ + c p₂ + c p₃ + c p₄))
    (hc : Measurable c) {B : ℝ} (hB : ∀ g, |c g| ≤ B)
    (M : ℕ) [NeZero M] (μ : Measure (GaugeConfig d (2 * M) G)) (hprob : IsProbabilityMeasure μ)
    (hμ : TranslationInvariant μ) :
    ∫ U, wilsonAction c (blockMap M U) ∂μ ≤ (16 / (2 : ℝ) ^ d) * ∫ U, wilsonAction c U ∂μ := by
  haveI := hprob
  exact integral_wilsonAction_blockMap_le hconj hquad hc hB M μ hμ

/-! ### The iterated tower -/

/-- `k` successive applications of the real `blockMap`, from the torus of size
`2^k · M₀` down to size `M₀`. -/
noncomputable def towerConfig (M₀ : ℕ) [NeZero M₀] :
    (k : ℕ) → GaugeConfig d (towerSize M₀ k) G → GaugeConfig d M₀ G
  | 0, U => U
  | k + 1, U => towerConfig M₀ k (blockMap (towerSize M₀ k) U)

theorem measurable_towerConfig (M₀ : ℕ) [NeZero M₀] :
    ∀ k : ℕ, Measurable (towerConfig (d := d) (G := G) M₀ k)
  | 0 => measurable_id
  | k + 1 => (measurable_towerConfig M₀ k).comp (measurable_blockMap (towerSize M₀ k))

/-- **Iterated tower bound, any dimension**: `E[S(towerConfig k U)] ≤ (16/2^d)^k · E[S(U)]`. -/
theorem integral_wilsonAction_towerConfig_le {c : G → ℝ} (hconj : ConjInvariant c)
    (hquad : ∀ p₁ p₂ p₃ p₄ : G, c (p₁ * p₂ * p₃ * p₄) ≤ 4 * (c p₁ + c p₂ + c p₃ + c p₄))
    (hc : Measurable c) {B : ℝ} (hB : ∀ g, |c g| ≤ B) (M₀ : ℕ) [NeZero M₀] :
    ∀ (k : ℕ) (μ : Measure (GaugeConfig d (towerSize M₀ k) G)), IsProbabilityMeasure μ →
      TranslationInvariant μ →
      ∫ U, wilsonAction c (towerConfig M₀ k U) ∂μ
        ≤ (16 / (2 : ℝ) ^ d) ^ k * ∫ U, wilsonAction c U ∂μ
  | 0, μ, _, _ => by
    rw [pow_zero, one_mul]
    exact le_rfl
  | k + 1, μ, hprob, hμ => by
    have hstep := integral_wilsonAction_blockMap_le' hconj hquad hc hB (towerSize M₀ k) μ hprob hμ
    have ih := integral_wilsonAction_towerConfig_le hconj hquad hc hB M₀ k
      (effectiveMeasure (towerSize M₀ k) μ) (effectiveMeasure_isProbability' _ μ hprob)
      hμ.effectiveMeasure
    have e1 := integral_effectiveMeasure (towerSize M₀ k) μ
        (h := fun V => wilsonAction c (towerConfig M₀ k V))
        (((measurable_wilsonAction hc).comp (measurable_towerConfig M₀ k)).aestronglyMeasurable)
    have e2 := integral_effectiveMeasure (towerSize M₀ k) μ
        (h := fun V => wilsonAction c V)
        ((measurable_wilsonAction hc).aestronglyMeasurable)
    rw [e1, e2] at ih
    have hr : (0 : ℝ) ≤ (16 / (2 : ℝ) ^ d) ^ k := by positivity
    calc ∫ U, wilsonAction c (towerConfig M₀ (k + 1) U) ∂μ
        ≤ (16 / (2 : ℝ) ^ d) ^ k * ∫ U, wilsonAction c (blockMap (towerSize M₀ k) U) ∂μ := ih
      _ ≤ (16 / (2 : ℝ) ^ d) ^ k * ((16 / (2 : ℝ) ^ d) * ∫ U, wilsonAction c U ∂μ) :=
          mul_le_mul_of_nonneg_left hstep hr
      _ = (16 / (2 : ℝ) ^ d) ^ (k + 1) * ∫ U, wilsonAction c U ∂μ := by ring

/-- One `towerStepDown` of the repo's measure tower: preserves translation invariance and
contracts the expected Wilson cost by `16/2^d` (or leaves it unchanged at the clamp). -/
theorem towerStepDown_translationInvariant (M₀ : ℕ) [NeZero M₀] :
    ∀ (r : ℕ) (ν : Measure (GaugeConfig d (towerSize M₀ r) G)),
      TranslationInvariant ν → TranslationInvariant (towerStepDown (d := d) (G := G) M₀ r ν)
  | 0, _, h => h
  | _ + 1, _, h => h.effectiveMeasure

theorem towerMeasure_translationInvariant (M₀ : ℕ) [NeZero M₀] (n : ℕ)
    (μ : Measure (GaugeConfig d (towerSize M₀ n) G)) (hμ : TranslationInvariant μ) (k : ℕ) :
    TranslationInvariant (towerMeasure M₀ n μ k) := by
  induction k with
  | zero => exact hμ
  | succ k ih => exact towerStepDown_translationInvariant M₀ (n - k) _ ih

end Lattice

/-! ## Part 3 — instantiation at `SU(N_c)` with the normalized Wilson cost -/

section SUN

/-- `SU(N_c)` is second countable — makes multiplication and inversion measurable. -/
local instance instSecondCountableSUN' (N_c : ℕ) :
    SecondCountableTopology ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ) := by
  haveI hsc : SecondCountableTopology (Matrix (Fin N_c) (Fin N_c) ℂ) := by
    change SecondCountableTopology (Fin N_c → Fin N_c → ℂ)
    infer_instance
  exact TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val

variable (N_c : ℕ) [NeZero N_c]

/-- The inclusion `SU(N_c) → U(N_c)`. -/
def suToU : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ) →* ↥(Matrix.unitaryGroup (Fin N_c) ℂ) where
  toFun g := ⟨g.1, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The normalized Wilson plaquette cost `1 - Re tr U / N_c` on `SU(N_c)`. -/
noncomputable def plaquetteCost (g : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) : ℝ :=
  1 - (Matrix.trace (g : Matrix (Fin N_c) (Fin N_c) ℂ)).re / (N_c : ℝ)

theorem plaquetteCost_eq_cost (g : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    plaquetteCost N_c g = cost (suToU N_c g) := rfl

/-- Tie to the repo's `wilsonPlaquetteEnergy`. -/
theorem plaquetteCost_eq_wilsonPlaquetteEnergy (g : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    plaquetteCost N_c g = 1 - wilsonPlaquetteEnergy N_c g / (N_c : ℝ) := rfl

theorem plaquetteCost_one : plaquetteCost N_c 1 = 0 := by
  have hn : (N_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_c)
  rw [plaquetteCost_eq_wilsonPlaquetteEnergy, wilsonPlaquetteEnergy_one, div_self hn, sub_self]

theorem plaquetteCost_nonneg (g : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    0 ≤ plaquetteCost N_c g := by
  rw [plaquetteCost_eq_cost]
  exact cost_nonneg _

theorem plaquetteCost_le_two (g : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    plaquetteCost N_c g ≤ 2 := by
  rw [plaquetteCost_eq_cost]
  exact cost_le_two _

theorem plaquetteCost_abs_le (g : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    |plaquetteCost N_c g| ≤ 2 := by
  rw [abs_of_nonneg (plaquetteCost_nonneg N_c g)]
  exact plaquetteCost_le_two N_c g

theorem plaquetteCost_conjInvariant : ConjInvariant (plaquetteCost N_c) := by
  intro g x
  rw [plaquetteCost_eq_cost, plaquetteCost_eq_cost, map_mul, map_mul, map_inv, cost_conj]

theorem plaquetteCost_mul4_le (p₁ p₂ p₃ p₄ : ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    plaquetteCost N_c (p₁ * p₂ * p₃ * p₄)
      ≤ 4 * (plaquetteCost N_c p₁ + plaquetteCost N_c p₂ + plaquetteCost N_c p₃
          + plaquetteCost N_c p₄) := by
  simp only [plaquetteCost_eq_cost, map_mul]
  exact cost_mul4_le _ _ _ _

theorem continuous_plaquetteCost : Continuous (plaquetteCost N_c) := by
  unfold plaquetteCost
  fun_prop

theorem measurable_plaquetteCost : Measurable (plaquetteCost N_c) :=
  (continuous_plaquetteCost N_c).measurable

/-- **Total Wilson cost**: the repo's `wilsonAction` with the normalized plaquette cost. -/
noncomputable def totalWilsonCost {d N : ℕ} [NeZero d] [NeZero N]
    (U : GaugeConfig d N ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) : ℝ :=
  wilsonAction (plaquetteCost N_c) U

/-- The cost of a single (coarse or fine) plaquette. -/
noncomputable def coarsePlaquetteCost {d N : ℕ} [NeZero d] [NeZero N]
    (U : GaugeConfig d N ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ))
    (p : ConcretePlaquette d N) : ℝ :=
  plaquetteCost N_c (plaquetteHolonomy U p)

theorem totalWilsonCost_eq_sum {d N : ℕ} [NeZero d] [NeZero N]
    (U : GaugeConfig d N ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    totalWilsonCost N_c U = ∑ p : ConcretePlaquette d N, coarsePlaquetteCost N_c U p := rfl

theorem totalWilsonCost_nonneg {d N : ℕ} [NeZero d] [NeZero N]
    (U : GaugeConfig d N ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    0 ≤ totalWilsonCost N_c U := by
  rw [totalWilsonCost_eq_sum]
  exact Finset.sum_nonneg fun p _ => plaquetteCost_nonneg N_c _

variable {d : ℕ} [NeZero d]

/-- **Deterministic local 2x2 bound for the real `blockMap` on `SU(N_c)`**: the cost of a
coarse plaquette is at most `4 ×` the sum of the costs of its four fine plaquettes. -/
theorem coarsePlaquetteCost_blockMap_le (M : ℕ) [NeZero M]
    (U : GaugeConfig d (2 * M) ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ))
    (p : ConcretePlaquette d M) :
    coarsePlaquetteCost N_c (blockMap M U) p
      ≤ 4 * (coarsePlaquetteCost N_c U (fineP00 p) + coarsePlaquetteCost N_c U (fineP10 p)
          + coarsePlaquetteCost N_c U (fineP01 p) + coarsePlaquetteCost N_c U (fineP11 p)) :=
  cost_plaquetteHolonomy_blockMap_le (plaquetteCost_conjInvariant N_c)
    (plaquetteCost_mul4_le N_c) M U p

/-- **Shift-summed deterministic bound, any `d`** (count: `4 · 4 = 16` on the right, `2^d`
terms on the left, i.e. the averaged factor is `16 / 2^d = 2^(4-d)`). -/
theorem sum_shift_totalWilsonCost_blockMap_le (M : ℕ) [NeZero M]
    (U : GaugeConfig d (2 * M) ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    ∑ σ : Fin d → ZMod 2, totalWilsonCost N_c (blockMap M (shiftConfig (sigVec M σ) U))
      ≤ 16 * totalWilsonCost N_c U :=
  sum_shift_wilsonAction_blockMap_le (plaquetteCost_conjInvariant N_c)
    (plaquetteCost_mul4_le N_c) M U

/-- **Expectation bound, any `d`**, with the exact dimensional factor `16 / 2^d`. -/
theorem integral_totalWilsonCost_blockMap_le_general (M : ℕ) [NeZero M]
    (μ : Measure (GaugeConfig d (2 * M) ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)))
    [IsProbabilityMeasure μ] (hμ : TranslationInvariant μ) :
    ∫ U, totalWilsonCost N_c (blockMap M U) ∂μ
      ≤ (16 / (2 : ℝ) ^ d) * ∫ U, totalWilsonCost N_c U ∂μ :=
  integral_wilsonAction_blockMap_le (plaquetteCost_conjInvariant N_c)
    (plaquetteCost_mul4_le N_c) (measurable_plaquetteCost N_c) (plaquetteCost_abs_le N_c) M μ hμ

/-- **Iterated tower bound, any `d`**. -/
theorem integral_totalWilsonCost_towerConfig_le_general (M₀ : ℕ) [NeZero M₀] (k : ℕ)
    (μ : Measure (GaugeConfig d (towerSize M₀ k) ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)))
    [hprob : IsProbabilityMeasure μ] (hμ : TranslationInvariant μ) :
    ∫ U, totalWilsonCost N_c (towerConfig M₀ k U) ∂μ
      ≤ (16 / (2 : ℝ) ^ d) ^ k * ∫ U, totalWilsonCost N_c U ∂μ :=
  integral_wilsonAction_towerConfig_le (plaquetteCost_conjInvariant N_c)
    (plaquetteCost_mul4_le N_c) (measurable_plaquetteCost N_c) (plaquetteCost_abs_le N_c)
    M₀ k μ hprob hμ

/-! ### The critical dimension `d = 4` -/

/-- **`d = 4`, deterministic**: summed over the `16` sublattice shifts. -/
theorem sum_shift_totalWilsonCost_blockMap_le_four (M : ℕ) [NeZero M]
    (U : GaugeConfig 4 (2 * M) ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)) :
    ∑ σ : Fin 4 → ZMod 2, totalWilsonCost N_c (blockMap M (shiftConfig (sigVec M σ) U))
      ≤ 16 * totalWilsonCost N_c U :=
  sum_shift_totalWilsonCost_blockMap_le N_c M U

/-- **`d = 4` RG MONOTONICITY** of the expected Wilson cost under the real `blockMap`, for
ANY translation-invariant probability measure. -/
theorem integral_totalWilsonCost_blockMap_le (M : ℕ) [NeZero M]
    (μ : Measure (GaugeConfig 4 (2 * M) ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)))
    [IsProbabilityMeasure μ] (hμ : TranslationInvariant μ) :
    ∫ U, totalWilsonCost N_c (blockMap M U) ∂μ ≤ ∫ U, totalWilsonCost N_c U ∂μ := by
  have h := integral_totalWilsonCost_blockMap_le_general N_c M μ hμ
  norm_num at h
  exact h

/-- **`d = 4` iterated tower bound**: `k` steps of `blockMap`. -/
theorem integral_totalWilsonCost_towerConfig_le (M₀ : ℕ) [NeZero M₀] (k : ℕ)
    (μ : Measure (GaugeConfig 4 (towerSize M₀ k) ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)))
    [IsProbabilityMeasure μ] (hμ : TranslationInvariant μ) :
    ∫ U, totalWilsonCost N_c (towerConfig M₀ k U) ∂μ ≤ ∫ U, totalWilsonCost N_c U ∂μ := by
  have h := integral_totalWilsonCost_towerConfig_le_general N_c M₀ k μ hμ
  norm_num at h
  exact h

/-- One step of the repo's `towerStepDown` does not increase the expected cost (`d = 4`). -/
theorem integral_totalWilsonCost_towerStepDown_le (M₀ : ℕ) [NeZero M₀] :
    ∀ (r : ℕ) (ν : Measure (GaugeConfig 4 (towerSize M₀ r)
        ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ))),
      IsProbabilityMeasure ν → TranslationInvariant ν →
      ∫ V, totalWilsonCost N_c V ∂(towerStepDown M₀ r ν) ≤ ∫ U, totalWilsonCost N_c U ∂ν
  | 0, _, _, _ => le_rfl
  | m + 1, ν, hprob, hν => by
    have e := integral_effectiveMeasure (towerSize M₀ m) ν
      (h := fun V => totalWilsonCost N_c V)
      ((measurable_wilsonAction (measurable_plaquetteCost N_c)).aestronglyMeasurable)
    have h := integral_wilsonAction_blockMap_le' (plaquetteCost_conjInvariant N_c)
      (plaquetteCost_mul4_le N_c) (measurable_plaquetteCost N_c) (plaquetteCost_abs_le N_c)
      (towerSize M₀ m) ν hprob hν
    norm_num at h
    exact e.le.trans h

/-- **`d = 4` monotonicity along the repo's own measure tower `towerMeasure`.** -/
theorem integral_totalWilsonCost_towerMeasure_le (M₀ : ℕ) [NeZero M₀] (n : ℕ)
    (μ : Measure (GaugeConfig 4 (towerSize M₀ n) ↥(Matrix.specialUnitaryGroup (Fin N_c) ℂ)))
    [IsProbabilityMeasure μ] (hμ : TranslationInvariant μ) (k : ℕ) :
    ∫ V, totalWilsonCost N_c V ∂(towerMeasure M₀ n μ k) ≤ ∫ U, totalWilsonCost N_c U ∂μ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (integral_totalWilsonCost_towerStepDown_le N_c M₀ (n - k) _
      (towerMeasure_isProbability M₀ n μ k)
      (towerMeasure_translationInvariant M₀ n μ hμ k)).trans ih

end SUN

end YangMills.RG.BlockMono

#print axioms YangMills.RG.BlockMono.unitary_2x2_parallelogram_S2
#print axioms YangMills.RG.BlockMono.unitary_2x2_parallelogram_S1
#print axioms YangMills.RG.BlockMono.unitary_2x2_plaquette_bound
#print axioms YangMills.RG.BlockMono.plaquetteHolonomy_blockMap
#print axioms YangMills.RG.BlockMono.coarsePlaquetteCost_blockMap_le
#print axioms YangMills.RG.BlockMono.embed_add_sigVec_bijective
#print axioms YangMills.RG.BlockMono.sum_shift_totalWilsonCost_blockMap_le_four
#print axioms YangMills.RG.BlockMono.integral_totalWilsonCost_blockMap_le_general
#print axioms YangMills.RG.BlockMono.integral_totalWilsonCost_blockMap_le
#print axioms YangMills.RG.BlockMono.integral_totalWilsonCost_towerConfig_le
#print axioms YangMills.RG.BlockMono.integral_totalWilsonCost_towerMeasure_le
#print axioms YangMills.RG.BlockMono.translationInvariant_dirac_trivialConfig
#print axioms YangMills.RG.BlockMono.blockMap_shiftConfig
#print axioms YangMills.RG.BlockMono.TranslationInvariant.effectiveMeasure

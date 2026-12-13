import YangMills.RG.WilsonBlockCost

/-!
# Large fields under the actual tower of Wilson pushforwards

On a doubled torus both links in each coarse product see the same
central sign. The sign cancels, so for even n every stage from the first
block on has *identical law* at opposite bare couplings. This brings the
identity-centred plaquette bound to positive coupling at those stages.
-/

noncomputable section
namespace YangMills.RG.Plaquette
open MeasureTheory GaugeConfig
variable {n d L : ℕ} [NeZero n] [NeZero d] [NeZero L]

omit [NeZero d] [NeZero n] in
theorem phase_parallel (hn : Even n) (s : FinBox d L) (i : Fin d) :
    phase (flip hn) (s.shift i) i = phase (flip hn) s i := by
  unfold phase
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [h, FinBox.shift]

omit [NeZero n] in
theorem block_twist (hn : Even n) (x : Links d (2*L) n) :
    blockMap L (gaugeConfigEquiv (twist d (2*L) hn * x)) = blockMap L (gaugeConfigEquiv x) := by
  rw [blockMap_gaugeConfigEquiv, blockMap_gaugeConfigEquiv]
  congr 1
  funext e
  simp only [Pi.mul_apply, twist, fineEdgeAPos, fineEdgeBPos, fineEdgeA, fineEdgeB, phase_parallel]
  have h (s : FinBox d (2*L)) (i : Fin d) (a b : SU n) :
      phase (flip hn) s i * a * (phase (flip hn) s i * b) = a * b := by
    unfold phase
    rw [← mul_assoc, mul_assoc _ a, ← ((flip_central hn a).pow_left _).eq, ← mul_assoc,
        ← sq, pow_right_comm, flip_squared, one_pow, one_mul]
  exact h _ _ _ _

theorem effective_sign (hn : Even n) (β : ℝ) :
    effectiveMeasure L (law d (2*L) n β) = effectiveMeasure L (law d (2*L) n (-β)) := by
  ext D hD
  rw [effectiveMeasure, effectiveMeasure, Measure.map_apply (measurable_blockMap L) hD,
    Measure.map_apply (measurable_blockMap L) hD]
  have hm := hD.preimage (measurable_blockMap L)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact twist_event hn (even_two_mul L) β hm hm (by
    intro x
    simp only [Set.mem_preimage, block_twist hn])

/-- Exact cancellation of the central background on every blocked law. -/
theorem tower_sign (hn : Even n) (r k : ℕ) (β : ℝ) :
    towerMeasure L (r+1) (law d (towerSize L (r+1)) n β) (k+1) =
      towerMeasure L (r+1) (law d (towerSize L (r+1)) n (-β)) (k+1) := by
  induction k with
  | zero => exact effective_sign (L:=towerSize L r) hn β
  | succ k ih => rw [towerMeasure_succ, ih]; rfl

theorem many_cost {m : ℕ} {δ : ℝ} (hd : 0 ≤ δ) {A : Config d L n} (ha : A ∈ many n δ m) :
    (m:ℝ) * δ^2 / 2 ≤ action A := by
  obtain ⟨S, hS⟩ := Set.mem_iUnion.mp ha
  obtain ⟨hs,h⟩ := Set.mem_iUnion.mp hS
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (m:ℝ) ≤ S.card)
      (sq_nonneg _)) (by norm_num)) (large_cost hd h)

/-- The exponent pays 4^k for the fine area of each stage-k face. -/
theorem tower_peierls (r k m : ℕ) {β δ ρ : ℝ} (hb : 0 ≤ β) (hd : 0 ≤ δ) (hr : 0 < ρ) :
    (towerMeasure L r (law d (towerSize L r) n (-β)) k).real (many n δ m) ≤
      Real.exp (-β * ((m:ℝ)*δ^2/2 / 4^k -
        Fintype.card (ConcretePlaquette d (towerSize L r)) * (8*ρ^2))) /
      ballMass n ρ ^ Fintype.card (PosEdge d (towerSize L r)) := by
  have hm := measurable_many (d:=d) (L:=towerSize L (r-k)) (n:=n) δ m
  have hi := measurable_iteratedBlockMap (d:=d) (G:=SU n) L r k
  rw [towerMeasure_eq_map_iterated, Measure.real, Measure.map_apply hi hm]
  apply action_tail hb hr (hm.preimage hi)
  intro A h
  rw [div_le_iff₀ (by positivity), mul_comm (action A)]
  exact (many_cost hd h).trans (iterated_action _ _ A)

/-- A positive bare coupling with identity-centred *coarse* defects. -/
theorem tower_peierls_positive (hn : Even n) (r k m : ℕ) {β δ ρ : ℝ}
    (hb : 0 ≤ β) (hd : 0 ≤ δ) (hr : 0 < ρ) :
    (towerMeasure L (r+1) (law d (towerSize L (r+1)) n β) (k+1)).real (many n δ m) ≤
      Real.exp (-β * ((m:ℝ)*δ^2/2 / 4^(k+1) -
        Fintype.card (ConcretePlaquette d (towerSize L (r+1))) * (8*ρ^2))) /
      ballMass n ρ ^ Fintype.card (PosEdge d (towerSize L (r+1))) := by
  rw [tower_sign hn]
  exact tower_peierls _ _ _ hb hd hr

open Filter

/-- At fixed volume and scale, the cost of the small-link comparison
region can be absorbed at sufficiently large inverse coupling. -/
theorem tower_peierls_eventually (d L n : ℕ) [NeZero d] [NeZero L] [NeZero n]
    (r k : ℕ) {m : ℕ} (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ β : ℝ in atTop,
      (towerMeasure L r (law d (towerSize L r) n (-β)) k).real (many n δ m) ≤
        Real.exp (-β * ((m:ℝ) * δ^2 / 8 / 4^k)) := by
  let P : ℝ := Fintype.card (ConcretePlaquette d (towerSize L r))
  let E : ℝ := Fintype.card (PosEdge d (towerSize L r))
  let c := (m:ℝ) * δ^2 / 8 / 4^k
  have hp : 0 ≤ P := by unfold P; positivity
  have hc : 0 < c := by unfold c; positivity
  let ρ := Real.sqrt (c / (4 * (P+1)))
  have hr : 0 < ρ := by unfold ρ; positivity
  have hρ : P * (8*ρ^2) ≤ 2*c := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : P ≤ P+1)
      (by positivity : 0 ≤ 8*ρ^2)) (le_of_eq ?_)
    unfold ρ
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (E * (-Real.log (ballMass n ρ)) / c)] with β hb he
  rw [div_le_iff₀ hc] at he
  refine (tower_peierls r k m hb hd.le hr).trans ?_
  rw [← Real.exp_log (ballMass_pos n hr), ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp,
    show (m:ℝ) * δ^2 / 2 / 4^k = 4*c by unfold c; ring]
  change -β * (4*c - P * (8*ρ^2)) - E * Real.log (ballMass n ρ) ≤ -β * c
  linarith [mul_le_mul_of_nonneg_left hρ hb]

/-- At positive bare coupling with even n, a tail for at least m
identity-centred defects anywhere on the blocked lattice. -/
theorem tower_peierls_positive_eventually (d L : ℕ) [NeZero d] [NeZero L] (hn : Even n)
    (r k : ℕ) {m : ℕ} (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ β : ℝ in atTop,
      (towerMeasure L (r+1) (law d (towerSize L (r+1)) n β) (k+1)).real (many n δ m) ≤
        Real.exp (-β * ((m:ℝ) * δ^2 / 8 / 4^(k+1))) := by
  filter_upwards [tower_peierls_eventually d L n (r+1) (k+1) hm hd] with β hβ
  rw [tower_sign hn]
  exact hβ

end YangMills.RG.Plaquette

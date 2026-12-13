import YangMills.RG.WilsonCenterTwist
import YangMills.RG.ConcreteGaugeRGSupport

/-!
# Cost of a coarse defect in fine plaquette units

Cyclic invariance and cancellation on shared edges control the energy
of a glued rectangle by the energies of its parts. Child faces are
disjoint as the parent ranges over all sites and coordinate planes.
-/

noncomputable section
namespace YangMills.RG.Plaquette
open GaugeConfig Finset
open scoped Matrix.Norms.Frobenius
variable {n d L : ℕ} [NeZero n]

theorem cost_comm (a b : SU n) : cost (a*b) = cost (b*a) := by
  change (n:ℝ) - (a.val * b.val).trace.re = (n:ℝ) - (b.val * a.val).trace.re
  rw [Matrix.trace_mul_comm]

theorem cost_mul (a b : SU n) : cost (a*b) ≤ 2*(cost a + cost b) := by
  have h (x : SU n) : cost x = (radius x)^2/2 := cost_eq x
  rw [h, h, h]
  have hi := pow_le_pow_left₀ (show 0 ≤ radius (a*b) from norm_nonneg _) (radius_mul a b) 2
  linarith [sq_nonneg (radius a - radius b)]

theorem cost_glue (a b c d z : SU n) :
    cost (a*d*c*b) ≤ 2*(cost (a*z*b) + cost (c*z⁻¹*d)) := by
  have h := cost_mul (b*(a*z)) (z⁻¹*d*c)
  rw [cost_comm b (a*z), cost_comm (z⁻¹*d) c, ← mul_assoc c, cost_comm (b*(a*z)),
    show z⁻¹*d*c*(b*(a*z)) = z⁻¹*(d*c*b*a*z) by group, cost_comm z⁻¹, mul_inv_cancel_right,
    cost_comm (d*c*b) a, ← mul_assoc, ← mul_assoc] at h
  exact h

theorem cost_row (a b c d e f z : SU n) :
    cost (a*b*d*(e*f)⁻¹*c⁻¹) ≤
      2*(cost (a*z*e⁻¹*c⁻¹) + cost (b*d*f⁻¹*z⁻¹)) := by
  simpa only [mul_assoc, mul_inv_rev, mul_one] using cost_glue a (e⁻¹*c⁻¹) (b*d*f⁻¹) 1 z

theorem cost_cell (a b c d e f g h k u z t : SU n) :
    cost (a*b*(d*h)*(e*f)⁻¹*(c*g)⁻¹) ≤
      4*(cost (a*z*u⁻¹*c⁻¹) + cost (b*d*k⁻¹*z⁻¹) +
        (cost (u*t*e⁻¹*g⁻¹) + cost (k*h*f⁻¹*t⁻¹))) := by
  have h1 := cost_row a b c d u k z
  have h2 := cost_row u k g h e f t
  have hi := cost_mul (c⁻¹*(a*b*d*(u*k)⁻¹)) (u*k*h*(e*f)⁻¹*g⁻¹)
  rw [cost_comm c⁻¹ (a*b*d*(u*k)⁻¹),
    show c⁻¹*(a*b*d*(u*k)⁻¹)*(u*k*h*(e*f)⁻¹*g⁻¹) = c⁻¹*(a*b*(d*h)*(e*f)⁻¹*g⁻¹) by group,
    cost_comm c⁻¹, show a*b*(d*h)*(e*f)⁻¹*g⁻¹*c⁻¹ = a*b*(d*h)*(e*f)⁻¹*(c*g)⁻¹ by group] at hi
  linarith

def child (q : ConcretePlaquette d L × Fin 2 × Fin 2) : ConcretePlaquette d (2*L) :=
  ⟨fun i => ⟨2*(q.1.site i).val +
    (if i = q.1.dir1 then q.2.1.val else if i = q.1.dir2 then q.2.2.val else 0),
    by have := (q.1.site i).isLt; split_ifs <;> omega⟩, q.1.dir1, q.1.dir2, q.1.hlt⟩

theorem child_injective : Function.Injective (child (d:=d) (L:=L)) := by
  rintro ⟨⟨x,i,j,hij⟩,a,b⟩ ⟨⟨y,k,l,hkl⟩,c,e⟩ h
  have hi : i = k := congrArg ConcretePlaquette.dir1 h
  have hj : j = l := congrArg ConcretePlaquette.dir2 h
  subst k l
  have hs (r : Fin d) := congrArg (fun p => (ConcretePlaquette.site p r).val) h
  simp only [child] at hs
  have hx : x = y := by
    funext r
    apply Fin.ext
    specialize hs r
    split_ifs at hs <;> omega
  have ha : a = c := by
    apply Fin.ext
    specialize hs i
    simp at hs
    omega
  have hb : b = e := by
    apply Fin.ext
    specialize hs j
    simp [hij.ne'] at hs
    omega
  subst y c e
  rfl

variable [NeZero d] [NeZero L]

omit [NeZero d] in
theorem child_sites (p : ConcretePlaquette d L) :
    (child (p,0,0)).site = coarseSiteEmbed p.site ∧
    (child (p,1,0)).site = (coarseSiteEmbed p.site).shift p.dir1 ∧
    (child (p,0,1)).site = (coarseSiteEmbed p.site).shift p.dir2 ∧
    (child (p,1,1)).site = ((coarseSiteEmbed p.site).shift p.dir1).shift p.dir2 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    funext i
    apply Fin.ext
    by_cases h : i = p.dir2
    · subst i
      have := (p.site p.dir2).isLt
      simp [child, FinBox.shift, coarseSiteEmbed, p.hlt.ne',
        Nat.mod_eq_of_lt (by omega : 2*(p.site p.dir2).val+1 < 2*L)]
    · by_cases hi : i = p.dir1
      · subst i
        have := (p.site p.dir1).isLt
        simp [child, FinBox.shift, coarseSiteEmbed, h,
          Nat.mod_eq_of_lt (by omega : 2*(p.site p.dir1).val+1 < 2*L)]
      · simp [child, FinBox.shift, coarseSiteEmbed, h, hi]

theorem blocked_face_cost (A : Config d (2*L) n) (p : ConcretePlaquette d L) :
    cost (plaquetteHolonomy (blockMap L A) p) ≤
      4 * ∑ ij : Fin 2 × Fin 2, cost (plaquetteHolonomy A (child (p,ij))) := by
  obtain ⟨x,rfl⟩ := gaugeConfigEquiv.surjective A
  obtain ⟨h0,h1,h2,h3⟩ := child_sites p
  have hc : ∀ s : FinBox d (2*L), (s.shift p.dir2).shift p.dir1 =
      (s.shift p.dir1).shift p.dir2 := fun s => FinBox.shift_comm s _ _ p.hlt.ne'
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    add_add_add_comm, blockMap_gaugeConfigEquiv]
  simp only [links_hol, fineEdgeAPos, fineEdgeBPos, fineEdgeA, fineEdgeB,
    h0,h1,h2,h3, coarseSiteEmbed_shift]
  simp only [show ∀ i j, (child (p,i,j)).dir1 = p.dir1 from fun _ _ => rfl,
    show ∀ i j, (child (p,i,j)).dir2 = p.dir2 from fun _ _ => rfl, hc]
  exact cost_cell _ _ _ _ _ _ _ _ _ _ _ _

/-- All planes and all periodic seams. The factor four comes from
Cauchy-Schwarz for the four fine plaquettes. -/
theorem block_action (A : Config d (2*L) n) :
    action (blockMap L A) ≤ 4 * action A := by
  let f := fun p => cost (plaquetteHolonomy A p)
  calc
    _ ≤ ∑ p : ConcretePlaquette d L, 4 * ∑ ij : Fin 2 × Fin 2, f (child (p,ij)) :=
      sum_le_sum fun p _ => blocked_face_cost A p
    _ = 4 * ∑ p ∈ univ.image child, f p := by
      rw [sum_image child_injective.injOn, Fintype.sum_prod_type, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => cost_nonneg _)) (by norm_num)

theorem step_action (r : ℕ) (A : Config d (towerSize L r) n) :
    action (towerStepDownMap L r A) ≤ 4 * action A := by
  cases r with
  | zero =>
    have h : 0 ≤ action A := sum_nonneg (fun _ _ => cost_nonneg _)
    change action A ≤ _
    linarith
  | succ r => exact block_action A

theorem iterated_action (r k : ℕ) (A : Config d (towerSize L r) n) :
    action (iteratedBlockMap L r k A) ≤ 4^k * action A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedBlockMap_succ, Function.comp_apply, pow_succ', mul_assoc]
    exact (step_action _ _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end YangMills.RG.Plaquette

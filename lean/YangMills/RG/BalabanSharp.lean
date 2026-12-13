import YangMills.RG.BalabanDiagonal

/-!
# Sharpness of the normalized bounds

On the traceless principal branch the upper coefficient is optimal
at each n ≥ 2. After extracting 1/(2n) the lower coefficient is the
best possible function of δ alone, uniformly over ranks. Test angles
t, -t/m, ..., -t/m put the compensating trace in m equal pieces.
-/

noncomputable section
namespace YangMills.RG.Balaban
open Matrix Plaquette Real Filter Topology
open scoped Matrix.Norms.Frobenius
variable {δ t c : ℝ} {m : ℕ}

theorem factor_cont : Continuous factor :=
  (continuous_sinc.comp (continuous_id.div_const 2)).pow 2

theorem spikes (hm : 0 < m) (ht : 0 < t) (hp : t ≤ π) :
    ∃ (U : SU (m+1)) (H : Mat (m+1)), Chart U H ∧
      ‖Complex.I • H‖^2 = t^2 + t^2/m ∧
      factor t * (t^2 + t^2/m) ≤ radius U ^ 2 ∧
      radius U ^ 2 ≤ 2*(1 - cos t) + t^2/m := by
  let a : Fin (m+1) → ℝ := Fin.cases t (fun _ => -(t/m))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hsmall : |-(t/(m:ℝ))| ≤ t := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_self ht.le hm'
  have ha (i : Fin (m+1)) : |a i| ≤ t := by
    cases i using Fin.cases
    · exact (abs_of_pos ht).le
    · exact hsmall
  have hz : ∑ i, a i = 0 := by
    simp [Fin.sum_univ_succ, a, nsmul_eq_mul]
    field_simp
    ring
  obtain ⟨U,hc,hu⟩ := realize a (fun i => (ha i).trans hp) hz
  have he : (m:ℝ) * (-(t/m))^2 = t^2/m := by field_simp
  have hn : ∑ i, a i ^ 2 = t^2 + t^2/m := by
    simp [Fin.sum_univ_succ, a, nsmul_eq_mul, ← he]
  refine ⟨U,diagGen a,hc,(diag_norm a).trans hn,?_,?_⟩
  · rw [hu, ← hn, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (chord_bounds (ha i) hp).1
  · rw [hu, Fin.sum_univ_succ]
    refine add_le_add (le_refl _) ?_
    have hb := mul_le_mul_of_nonneg_left (chord_bounds hsmall hp).2 hm0.le
    rw [he] at hb
    simpa [a, nsmul_eq_mul] using hb

/-- No increase of the rank-independent lower multiplier is possible,
even with a strict radius bound and trace zero. -/
theorem sharp_lower (hd : 0 < δ) (hd' : δ < 2) (hc : factor (cap δ) < c) :
    ∃ (m : ℕ) (_ : 0 < m) (U : SU (m+1)) (H : Mat (m+1)), Chart U H ∧
      radius U < δ ∧ defect U < c * ‖Complex.I • H‖^2 / (2*((m+1 : ℕ):ℝ)) := by
  have ha : 0 < cap δ := arccos_pos.mpr (by nlinarith)
  have he : ∀ᶠ t in 𝓝[<] (cap δ), factor t < c :=
    (factor_cont.continuousAt.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hc',ht,ht'⟩ := (he.and ((eventually_gt_nhds ha).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Iio (cap δ))) |>.and self_mem_nhdsWithin)).exists
  have hp : cap δ ≤ π := arccos_le_pi _
  have h1 : 0 < δ^2 - 2*(1 - cos t) := by
    have hh := cos_lt_cos_of_nonneg_of_le_pi ht.le hp ht'
    rw [cap, cos_arccos (by nlinarith) (by nlinarith)] at hh
    linarith
  have h2 := mul_pos (sub_pos.mpr hc') (pow_pos ht 2)
  let r := min (δ^2 - 2*(1 - cos t)) ((c - factor t)*t^2)
  have hr : 0 < r := lt_min h1 h2
  obtain ⟨m,hm⟩ := exists_nat_gt (t^2 / r)
  have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
  have hm' : 0 < m := by exact_mod_cast hm0
  have hsmall : t^2 / m < r := by
    rw [div_lt_iff₀ hm0, mul_comm, ← div_lt_iff₀ hr]
    exact hm
  obtain ⟨h3,h4⟩ := lt_min_iff.mp hsmall
  obtain ⟨U,H,hch,hn,_,hu⟩ := spikes hm' ht (le_trans (le_of_lt ht') hp)
  refine ⟨m,hm',U,H,hch,?_,?_⟩
  · exact (sq_lt_sq₀ (show 0 ≤ radius U from norm_nonneg _) hd.le).mp (by linarith)
  · rw [defect_eq, hn]
    apply div_lt_div_of_pos_right _ (by positivity)
    have hc0 := (factor_pos ha.le hp).trans hc
    linarith [chord_exact t, mul_pos hc0 (show 0 < t^2/(m:ℝ) by positivity)]

/-- No decrease of the upper multiplier is possible at any fixed rank m+1 ≥ 2. -/
theorem sharp_upper (hm : 0 < m) (hd : 0 < δ) (hc : c < 1) :
    ∃ (U : SU (m+1)) (H : Mat (m+1)), Chart U H ∧
      radius U < δ ∧ c * ‖Complex.I • H‖^2 / (2*((m+1 : ℕ):ℝ)) < defect U := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), c < factor t :=
    (factor_cont.continuousAt.eventually (lt_mem_nhds
      (show c < factor 0 by simpa [factor] using hc))).filter_mono nhdsWithin_le_nhds
  have he' : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min (δ/2) π :=
    (eventually_lt_nhds (lt_min (by positivity : 0 < δ/2) pi_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',ht0⟩ := (he.and (he'.and self_mem_nhdsWithin)).exists
  obtain ⟨htδ,htπ⟩ := lt_min_iff.mp ht'
  change 0 < t at ht0
  obtain ⟨U,H,hch,hn,hl,hu⟩ := spikes hm ht0 htπ.le
  refine ⟨U,H,hch,?_,?_⟩
  · apply (sq_lt_sq₀ (show 0 ≤ radius U from norm_nonneg _) hd.le).mp
    have hh := (chord_bounds (abs_of_pos ht0).le htπ.le).2
    nlinarith [div_le_self (sq_nonneg t) hm']
  · rw [defect_eq, hn]
    exact div_lt_div_of_pos_right
      ((mul_lt_mul_of_pos_right ht (by positivity : 0 < t^2 + t^2/m)).trans_le hl) (by positivity)

end YangMills.RG.Balaban

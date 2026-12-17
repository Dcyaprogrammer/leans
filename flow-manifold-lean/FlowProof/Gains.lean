import FlowProof.Derivative

/-! Theorem 1, continuous-time scalar gain ordering and limits. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof.Gain
open Set Filter Topology

theorem psi_integral (l t : ℝ) :
    (∫ s in (1-t)..1, gamma l s) = psi l t := by
  let f := fun s : ℝ => aOpt l*s + (cOpt l/2)*s^2
  have h (s : ℝ) : HasDerivAt f (gamma l s) s := by
    have hi := hasDerivAt_id' s
    convert (hi.const_mul (aOpt l)).add ((hi.pow 2).const_mul (cOpt l/2)) using 1
    unfold gamma
    ring
  have hc : Continuous (gamma l) := by unfold gamma; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (hc.intervalIntegrable _ _)]
  dsimp [f,psi,N,aOpt,cOpt]
  ring

theorem g_formula (l : ℝ) : g l = b l * ∫ t in (0:ℝ)..1, weight l t := by
  unfold g density
  rw [intervalIntegral.integral_const_mul]

theorem deriv_pos {l : ℝ} (hl : 0 ≤ l) : 0 < deriv g l := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => boundary_deriv hl t)
    (((slope_cont l).intervalIntegrable 0 1).sub ((part_cont l).intervalIntegrable 0 1))
  rw [intervalIntegral.integral_sub ((slope_cont l).intervalIntegrable _ _)
    ((part_cont l).intervalIntegrable _ _)] at h
  have zero : boundary l 1 - boundary l 0 = 0 := by simp [boundary,W,J,omega]
  rw [zero] at h
  rw [(g_deriv hl).deriv, sub_eq_zero.mp h]
  have hp (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : 0 < positivePart l t := by
    exact mul_pos (Real.exp_pos _) (div_pos (mul_pos (mul_pos (by norm_num) ht.1)
      (table_pos hl ht.1 ht.2)) (pow_pos (den_pos hl) _))
  exact intervalIntegral.integral_pos zero_lt_one (part_cont l).continuousOn
    (fun t ht => (hp t ht).le) ⟨1,⟨zero_le_one,le_rfl⟩,hp 1 ⟨zero_lt_one,le_rfl⟩⟩

theorem g_strict : StrictMonoOn g (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun _ hl => (g_deriv hl).continuousAt.continuousWithinAt)
    (fun _ hl => deriv_pos (interior_subset hl))

private theorem psi_end (l : ℝ) : psi l 1 = (36*l+21)/den l := by
  unfold psi N
  ring

theorem rho_strict : StrictMonoOn rho (Ici 0) := by
  intro l hl m hm h
  change 0 ≤ l at hl
  change 0 ≤ m at hm
  unfold rho weight
  rw [Real.exp_lt_exp, neg_lt_neg_iff, psi_end, psi_end,
    div_lt_div_iff₀ (den_pos hm) (den_pos hl)]
  have hpos := mul_pos (sub_pos.mpr h) (show 0 < 36*l*m+21*l+21*m+516 by positivity)
  unfold den
  linarith

theorem rho_range {l : ℝ} (hl : 0 ≤ l) : 0 < rho l ∧ rho l < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  unfold rho weight
  rw [Real.exp_lt_one_iff, neg_lt_zero,psi_end]
  exact div_pos (by positivity) (den_pos hl)

theorem sandwich {l : ℝ} (hl : 0 ≤ l) : rho l ≤ g l ∧ g l ≤ b l := by
  have hb : 1 ≤ b l := le_add_of_nonneg_right (div_nonneg (by positivity) (den_pos hl).le)
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : rho l ≤ density l t ∧ density l t ≤ b l := by
    have h₁ : 0 ≤ psi l t := by
      apply div_nonneg _ (den_pos hl).le
      unfold N
      have p := ht.1
      have q := ht.2
      nlinarith [mul_nonneg hl p, mul_nonneg hl (sq_nonneg t)]
    have h₂ : psi l t ≤ psi l 1 := by
      apply div_le_div_of_nonneg_right _ (den_pos hl).le
      unfold N
      have p := ht.1
      have q := ht.2
      nlinarith [mul_nonneg hl (show 0 ≤ 1-t by linarith),
        mul_nonneg hl (show 0 ≤ 1-t^2 by nlinarith)]
    unfold density rho weight
    exact ⟨(Real.exp_le_exp.mpr (neg_le_neg h₂)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hb),
      mul_le_of_le_one_right (zero_le_one.trans hb)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₁))⟩
  have ha := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (intervalIntegrable_const (c := rho l)) ((density_cont l).intervalIntegrable _ _)
    (fun t ht => (h t ht).1)
  have hc := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((density_cont l).intervalIntegrable _ _) (intervalIntegrable_const (c := b l))
    (fun t ht => (h t ht).2)
  simpa [g,intervalIntegral.integral_const] using And.intro ha hc

private theorem ratio_limit (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Tendsto (fun l : ℝ => (a*l+c)/den l) atTop (𝓝 0) := by
  have hu : Tendsto (fun l : ℝ => (a+c)/l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with l hl
    exact div_nonneg (by positivity) (den_pos hl).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with l hl
    have hp : 0 < l := by linarith
    apply (div_le_div_iff₀ (den_pos hp.le) hp).mpr
    unfold den
    nlinarith [mul_nonneg ha hp.le, mul_nonneg hc hp.le, mul_nonneg hc (sq_nonneg l)]

theorem rho_limit : Tendsto rho atTop (𝓝 1) := by
  change Tendsto (fun x => Real.exp (-psi x 1)) atTop (𝓝 1)
  simpa [rho, weight, psi_end] using (ratio_limit 36 21 (by norm_num) (by norm_num)).neg.rexp

theorem g_limit : Tendsto g atTop (𝓝 1) := by
  have h : Tendsto b atTop (𝓝 1) := by
    have k := (ratio_limit 13 13 (by norm_num) (by norm_num)).const_add 1
    change Tendsto (fun x => 1+13*(x+1)/den x) atTop (𝓝 1)
    simpa [b,mul_add] using k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' rho_limit h
    ((eventually_ge_atTop 0).mono fun _ hl => (sandwich hl).1)
    ((eventually_ge_atTop 0).mono fun _ hl => (sandwich hl).2)

theorem g_range {l : ℝ} (hl : 0 ≤ l) : 0 < g l ∧ g l < 1 := by
  refine ⟨(rho_range hl).1.trans_le (sandwich hl).1, ?_⟩
  have hm : l < l+1 := by linarith
  have hn : 0 ≤ l+1 := hl.trans hm.le
  apply lt_of_lt_of_le (g_strict hl hn hm)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds g_limit
  filter_upwards [eventually_ge_atTop (l+1)] with x hx
  exact g_strict.monotoneOn hn (hn.trans hx) hx
end FlowProof.Gain

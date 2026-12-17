import FlowProof.Gains

/-! Variation of constants, one eigen-direction at a time. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof.Gain
open MeasureTheory

def factor (l t : ℝ) := weight l (1-t)
def path (l r z t : ℝ) :=
  (rho l*z + (∫ s in (0:ℝ)..t, factor l s)*(b l*r)) / factor l t

theorem factor_deriv (l t : ℝ) :
    HasDerivAt (factor l) (factor l t * gamma l t) t := by
  have h := (hasDerivAt_id' t).const_sub 1
  have d := ((h.const_mul (6*(l+6))).add
    ((h.pow 2).const_mul (15*(2*l-1)))).div_const (den l)
  convert d.neg.exp using 1
  unfold factor weight psi N gamma aOpt cOpt
  ring

private theorem factor_cont (l : ℝ) : Continuous (factor l) :=
  continuous_iff_continuousAt.mpr (fun t => (factor_deriv l t).continuousAt)

theorem path_solves (l r z : ℝ) :
    path l r z 0 = z ∧ ∀ t, HasDerivAt (path l r z) (b l*r-gamma l t*path l r z t) t := by
  have h0 : factor l 0 = rho l := by simp [factor,rho]
  have hρ : rho l ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · simp [path,h0,hρ]
  intro t
  have h := factor_cont l
  have hi := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  have hn : factor l t ≠ 0 := (Real.exp_pos _).ne'
  convert ((hi.mul_const (b l*r)).const_add (rho l*z)).div (factor_deriv l t) hn using 1
  unfold path
  field_simp [hn]
  ring

theorem terminal (l r z : ℝ) (x : ℝ → ℝ) (hx : x 0 = z)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt x (b l*r-gamma l t*x t) t) :
    x 1 = g l*r + rho l*z := by
  have h (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => factor l s*x s) (factor l t*(b l*r)) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    convert (factor_deriv l t).mul (hd t ht) using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (((factor_cont l).mul continuous_const).intervalIntegrable _ _)
  have h0 : factor l 0 = rho l := by simp [factor,rho]
  have h1 : factor l 1 = 1 := by simp [factor,weight,psi,N]
  have hw : (∫ t in (0:ℝ)..1, factor l t) = ∫ t in (0:ℝ)..1, weight l t := by
    unfold factor
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  rw [intervalIntegral.integral_mul_const,hw,h0,h1,hx] at he
  rw [g_formula]
  linarith

end FlowProof.Gain

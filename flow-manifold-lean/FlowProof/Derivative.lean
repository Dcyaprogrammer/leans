import FlowProof.Certificate
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Differentiation of the mean gain, including the boundary correction. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof.Gain
open Set MeasureTheory Filter Topology

def psi (l t : ℝ) := N l t / den l
def weight (l t : ℝ) := Real.exp (-psi l t)
def density (l t : ℝ) := b l * weight l t
def slope (l t : ℝ) := weight l t * (Dnum l t / den l^3)
def boundary (l t : ℝ) := weight l t * (W l t / den l^3)
def positivePart (l t : ℝ) := weight l t * (6*t*table l t (1-t)/den l^4)
def g (l : ℝ) := ∫ t in (0:ℝ)..1, density l t
def rho (l : ℝ) := weight l 1

theorem density_cont (l : ℝ) : Continuous (density l) := by
  unfold density weight psi N
  fun_prop

theorem slope_cont (l : ℝ) : Continuous (slope l) := by
  unfold slope weight psi Dnum U N
  fun_prop

theorem part_cont (l : ℝ) : Continuous (positivePart l) := by
  unfold positivePart weight psi N table
  fun_prop

private theorem den_deriv (l : ℝ) : HasDerivAt den (2*l+40) l := by
  have h := hasDerivAt_id' l
  convert (((h.pow 2).add (h.const_mul 40)).add_const 9) using 1
  ring

set_option maxHeartbeats 500000 in
theorem density_deriv {l : ℝ} (hd : den l ≠ 0) (t : ℝ) :
    HasDerivAt (fun x => density x t) (slope l t) l := by
  have h := hasDerivAt_id' l
  have hn : HasDerivAt (fun x => N x t) (6*t+30*t^2) l := by
    convert ((((h.add_const 6).const_mul 6).mul_const t).add
      ((((h.const_mul 2).sub_const 1).const_mul 15).mul_const (t^2))) using 1
    ring
  have hw : HasDerivAt (fun x => weight x t) (weight l t*(U l t/den l^2)) l := by
    convert (hn.div (den_deriv l) hd).neg.exp using 1
    unfold weight psi U
    ring
  have hb : HasDerivAt b (V l / den l^2) l := by
    convert ((((h.add_const 1).const_mul 13).div (den_deriv l) hd).const_add 1) using 1
    unfold V
    ring
  convert hb.mul hw using 1
  unfold slope Dnum b
  field_simp [hd]
  ring

set_option maxHeartbeats 700000 in
theorem boundary_deriv {l : ℝ} (hl : 0 ≤ l) (t : ℝ) :
    HasDerivAt (boundary l) (slope l t - positivePart l t) t := by
  have h := hasDerivAt_id' t
  have hn : HasDerivAt (N l) (Nt l t) t := by
    convert (h.const_mul (6*(l+6))).add ((h.pow 2).const_mul (15*(2*l-1))) using 1
    unfold Nt
    ring
  have hj : HasDerivAt (J l) (U l t+V l) t := by
    convert (h.mul (h.sub_const 1)).mul
      ((((((h.const_mul (10*l^2)).add_const (13*l^2)).sub
        (h.const_mul (10*l))).add_const (26*l)).sub (h.const_mul 290)).add_const 403) using 1
    unfold U V N den
    ring
  have ho : HasDerivAt omega (100*t^4+40*t^3-90*t^2) t := by
    convert ((((h.pow 3).const_mul 10).mul (h.sub_const 1)).mul
      ((h.const_mul 2).add_const 3)) using 1
    ring
  have hw : HasDerivAt (W l) (Wt l t) t :=
    (hj.const_mul (den l)).add (ho.const_mul (6*l^3))
  have hx : HasDerivAt (weight l) (weight l t * -(Nt l t/den l)) t :=
    (hn.div_const (den l)).neg.exp
  convert hx.mul (hw.div_const (den l^3)) using 1
  unfold slope positivePart
  have hd := (den_pos hl).ne'
  rw [show Dnum l t / den l^3 = Dnum l t * den l / den l^4 by
    rw [show den l^4 = den l^3 * den l by ring, mul_div_mul_right _ _ hd], certificate]
  field_simp [hd]
  ring

/- A local compact rectangle provides a uniform derivative bound. -/
set_option maxHeartbeats 600000 in
theorem g_deriv {l : ℝ} (hl : 0 ≤ l) :
    HasDerivAt g (∫ t in (0:ℝ)..1, slope l t) l := by
  let K := Icc (l-1/10) (l+1/10) ×ˢ Icc (0:ℝ) 1
  have hd (x : ℝ) (hx : l-1/10 ≤ x) : den x ≠ 0 := by
    unfold den
    nlinarith [sq_nonneg x]
  have hdK (p : ℝ × ℝ) (hp : p ∈ K) : den p.1 ≠ 0 := hd _ hp.1.1
  have hsc : ContinuousOn (fun p : ℝ × ℝ => slope p.1 p.2) K := by
    unfold slope weight psi Dnum U V N
    have cd : Continuous den := by unfold den; fun_prop
    fun_prop (disch := intros; solve_by_elim [hdK, pow_ne_zero])
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hsc
  have hb {x : ℝ} (hx : x ∈ Metric.ball l (1/10)) : x ∈ Icc (l-1/10) (l+1/10) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    constructor <;> linarith [hx.1,hx.2]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := density) (F' := slope) (bound := fun _ => C) (ε := 1/10) (by norm_num)
    (Eventually.of_forall fun x => (density_cont x).aestronglyMeasurable)
    ((density_cont l).intervalIntegrable _ _) (slope_cont l).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun t ht x hx => hC (x,t) ⟨hb hx, ?_⟩
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact ⟨ht.1.le,ht.2⟩
  · exact Eventually.of_forall fun t _ x hx => density_deriv (hd x (hb hx).1) t
end FlowProof.Gain

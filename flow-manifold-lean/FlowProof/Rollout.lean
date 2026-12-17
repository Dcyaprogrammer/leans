import FlowProof.Control
import FlowProof.Geometry
import Mathlib.Tactic.FunProp

/-! Expected tracking risk for a random demonstrated start and disturbance.
The disturbance enters only through the weighted moment conditions below. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof
open scoped RealInnerProductSpace
open MeasureTheory Set Filter Topology

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- m represents Mw. The tangent cost and normal noise have already been averaged.
The law may include extra randomness, such as the initial flow seed. -/
structure Rollout (μ : Measure Ω) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : Design) where
  h : ℝ
  hh : 0 ≤ h
  v : Ω → ℝ
  G : Ω → ℝ
  w : Ω → E
  m : Ω → E
  support : ∀ i, |v i| ≤ h
  contract : ∀ i, ‖m i‖ ≤ ‖w i‖
  meas : ∀ s : ℝ, AEStronglyMeasurable
    (fun i => 2*(v i+s*G i)*sat h (v i+s*G i)*(‖w i‖^2-⟪m i,w i⟫)) μ
  envelope : Integrable (fun i => 4*(|v i|+|G i|)*h*‖w i‖^2) μ
  int₀ : Integrable (fun i => v i^2*(‖w i‖^2-‖m i‖^2)) μ
  int₁ : Integrable (fun i => v i*G i*(‖w i‖^2-‖m i‖^2)) μ
  int₂ : Integrable (fun i => G i^2*(‖w i‖^2-‖m i‖^2)) μ
  base : (∫ i, v i^2*(‖w i‖^2-‖m i‖^2) ∂μ) = d.A + d.noise
  centered : (∫ i, v i*G i*(‖w i‖^2-‖m i‖^2) ∂μ) = 0
  second : (∫ i, G i^2*(‖w i‖^2-‖m i‖^2) ∂μ) = d.B

namespace Rollout
variable {μ : Measure Ω} {d : Design} (p : Rollout μ E d)
def z (s : ℝ) (i : Ω) := p.v i + s*p.G i
def refRisk (s : ℝ) (i : Ω) := p.z s i^2*(‖p.w i‖^2-‖p.m i‖^2)
def correction (s : ℝ) (i : Ω) :=
  2*p.z s i*sat p.h (p.z s i)*(‖p.w i‖^2-⟪p.m i,p.w i⟫)
def bound (i : Ω) := 4*(|p.v i|+|p.G i|)*p.h*‖p.w i‖^2
def tracking (s : ℝ) (i : Ω) :=
  ‖p.z s i • p.w i - sat p.h (p.z s i) • p.w i‖^2 -
  ‖p.z s i • p.m i - sat p.h (p.z s i) • p.w i‖^2
def total (s : ℝ) := (∫ i, p.tracking s i ∂μ) - d.noise - d.F

theorem reference (s : ℝ) :
    Integrable (p.refRisk s) μ ∧ (∫ i, p.refRisk s i ∂μ) = d.normal s + d.noise := by
  have e : p.refRisk s = fun i =>
      p.v i^2*(‖p.w i‖^2-‖p.m i‖^2) +
      2*s*(p.v i*p.G i*(‖p.w i‖^2-‖p.m i‖^2)) +
      s^2*(p.G i^2*(‖p.w i‖^2-‖p.m i‖^2)) := by
    funext i
    unfold refRisk z
    ring
  rw [e]
  have hi : Integrable (fun i => p.v i^2*(‖p.w i‖^2-‖p.m i‖^2) +
      2*s*(p.v i*p.G i*(‖p.w i‖^2-‖p.m i‖^2))) μ := p.int₀.add (p.int₁.const_mul (2*s))
  refine ⟨hi.add (p.int₂.const_mul (s^2)), ?_⟩
  rw [integral_add hi (p.int₂.const_mul (s^2))]
  rw [integral_add p.int₀ (p.int₁.const_mul (2*s)), integral_const_mul,
      integral_const_mul, p.base, p.centered,p.second]
  unfold Design.normal
  ring

theorem bound_nonneg (i : Ω) : 0 ≤ p.bound i := by
  have hh := p.hh
  unfold bound
  positivity

theorem corr_nonneg (s : ℝ) (i : Ω) : 0 ≤ p.correction s i :=
  (correction_bounds p.hh (p.z s i) (p.contract i)).1

theorem domination (s : ℝ) (i : Ω) :
    ‖p.correction s i‖ ≤ p.bound i * (1+|s|) := by
  have hz : |p.z s i| ≤ (|p.v i|+|p.G i|)*(1+|s|) := by
    unfold z
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    nlinarith [abs_nonneg (p.G i),mul_nonneg (abs_nonneg (p.v i)) (abs_nonneg s)]
  rw [Real.norm_eq_abs,abs_of_nonneg (p.corr_nonneg s i)]
  apply (correction_bounds p.hh (p.z s i) (p.contract i)).2.trans
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz p.hh) (sq_nonneg ‖p.w i‖)
  unfold bound
  linarith

theorem corr_int (s : ℝ) : Integrable (p.correction s) μ :=
  (p.envelope.mul_const (1+|s|)).mono' (p.meas s)
    (Eventually.of_forall (p.domination s))

theorem identity (s : ℝ) :
    p.total s = d.normal s - d.F - ∫ i, p.correction s i ∂μ := by
  have e : p.tracking s = fun i => p.refRisk s i - p.correction s i := by
    funext i
    simpa only [tracking,refRisk,correction,add_zero,sub_zero] using
      tracking_identity (p.w i) (p.m i) (p.z s i) (sat p.h (p.z s i)) 0 0
  unfold total
  rw [e,integral_sub (p.reference s).1 (p.corr_int s),(p.reference s).2]
  ring

theorem total_zero : p.total 0 < 0 := by
  have h : (∫ i, p.tracking 0 i ∂μ) ≤ 0 := by
    apply integral_nonpos
    intro i
    have hs : sat p.h (p.v i) = p.v i := by
      have h := abs_le.mp (p.support i)
      unfold sat
      rw [min_eq_right h.2,max_eq_right h.1]
    simp [tracking,z,hs]
  unfold total
  linarith [d.hn,d.hF]

theorem total_cont : Continuous p.total := by
  have hc : Continuous (fun s => ∫ i, p.correction s i ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine continuousAt_of_dominated (F := p.correction)
      (bound := fun i => p.bound i * (1+(|x|+1)))
      (Eventually.of_forall fun s => p.meas s) ?_
      (p.envelope.mul_const _) (Eventually.of_forall fun i => ?_)
    · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with s hs
      refine Eventually.of_forall fun i => (p.domination s i).trans
        (mul_le_mul_of_nonneg_left ?_ (p.bound_nonneg i))
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith [abs_sub_abs_le_abs_sub s x]
    · unfold correction sat z
      fun_prop
  rw [show p.total = fun s => d.normal s - d.F - ∫ i, p.correction s i ∂μ from funext p.identity]
  exact (show Continuous (fun s => d.normal s - d.F) by unfold Design.normal; fun_prop).sub hc

theorem correction_estimate (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ d.normal s - d.F - p.total s ∧
    d.normal s - d.F - p.total s ≤ (∫ i, p.bound i ∂μ) * (1+s) := by
  rw [p.identity,sub_sub_cancel,← integral_mul_const]
  refine ⟨integral_nonneg (p.corr_nonneg s), integral_mono (p.corr_int s)
    (p.envelope.mul_const (1+s)) ?_⟩
  intro i
  have h := p.domination s i
  rw [Real.norm_eq_abs,abs_of_nonneg hs] at h
  exact (le_abs_self _).trans h
end Rollout
end FlowProof

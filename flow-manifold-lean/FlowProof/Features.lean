import FlowProof.Profile
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The time-dependent normal equations in one output direction. E can be
the real L² space of demonstrations and base noise. A and Z are the expert
and noise coordinates in an eigenbasis. Inner products encode joint moments. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def residual (l : ℝ) (A Z : E) (t : ℝ) :=
  (b l-1-t*gamma l t) • A + (1-(1-t)*gamma l t) • Z

/-- Moment form of an admissible feature direction. -/
structure Feature (l : ℝ) (A Z : E) (q : ℝ → E) : Prop where
  cont : Continuous q
  moments : ∃ u v w : ℝ, ∀ t : ℝ,
    ⟪A,q t⟫ = u+l*t*(v+t*w) ∧ ⟪Z,q t⟫ = (1-t)*(v+t*w)

namespace Feature
variable {l : ℝ} {A Z : E} {q r : ℝ → E}

theorem state (X : E) (hz : ⟪Z,X⟫ = 0) : Feature l A Z (fun _ => X) :=
  ⟨continuous_const,⟨⟪A,X⟫,0,0,by intro t; simp [hz]⟩⟩

/-- Covers unused monomials once both cross moments vanish. -/
theorem unused (hc : Continuous q) (ha : ∀ t, ⟪A,q t⟫ = 0) (hz : ∀ t, ⟪Z,q t⟫ = 0) :
    Feature l A Z q :=
  ⟨hc,⟨0,0,0,by intro t; simp [ha,hz]⟩⟩

/-- X_t and t X_t. The first hypothesis is covariance diagonalization in
the chosen output row. Cross terms disappear by centering and independence. -/
theorem mixed (X Y : E) (a c : ℝ) (h : ⟪A,X⟫ = l*⟪Z,Y⟫)
    (hy : ⟪A,Y⟫ = 0) (hx : ⟪Z,X⟫ = 0) :
    Feature l A Z (fun t => (a+c*t) • (t • X + (1-t) • Y)) := by
  refine ⟨by fun_prop,0,a*⟪Z,Y⟫,c*⟪Z,Y⟫,?_⟩
  intro t
  simp only [real_inner_smul_right,inner_add_right,h,hy,hx]
  constructor <;> ring

theorem add (hq : Feature l A Z q) (hr : Feature l A Z r) :
    Feature l A Z (fun t => q t + r t) := by
  obtain ⟨u,v,w,h⟩ := hq.moments
  obtain ⟨x,y,z,k⟩ := hr.moments
  refine ⟨hq.cont.add hr.cont,u+x,v+y,w+z,?_⟩
  intro t
  simp only [inner_add_right,(h t).1,(h t).2,(k t).1,(k t).2]
  constructor <;> ring

theorem scale (hq : Feature l A Z q) (c : ℝ) :
    Feature l A Z (fun t => c • q t) := by
  obtain ⟨u,v,w,h⟩ := hq.moments
  refine ⟨continuous_const.smul hq.cont,c*u,c*v,c*w,?_⟩
  intro t
  simp only [real_inner_smul_right,(h t).1,(h t).2]
  constructor <;> ring

set_option maxHeartbeats 700000 in
theorem orthogonal (hl : 0 ≤ l) (hq : Feature l A Z q) :
    (∫ t in (0:ℝ)..1, ⟪residual l A Z t,q t⟫) = 0 := by
  obtain ⟨u,v,w,h⟩ := hq.moments
  let a := aOpt l
  let c := cOpt l
  let p := 1-a
  let r := l*(a/2+c/3)-1+2*a-c
  let s := -l*a-a+2*c
  let k := -l*c-c
  have hi := quartic (u*(a/2+c/3)+v*p) (-u*a+v*r+w*p)
    (-u*c+v*s+w*r) (v*k+w*s) (w*k)
  refine (intervalIntegral.integral_congr ?_).trans (hi.trans ?_)
  · intro t _
    simp only [residual,inner_add_left,real_inner_smul_left,(h t).1,(h t).2,b_eq hl,gamma]
    dsimp [p,r,s,k,a,c]
    ring
  · dsimp [p,r,s,k,a,c]
    obtain ⟨h₁,h₂⟩ := stationary hl
    linear_combination (-v/60)*h₁ + (-w/180)*h₂

def objective (x : ℝ → E) := ∫ t in (0:ℝ)..1, ‖x t‖^2

theorem pythagoras (hl : 0 ≤ l) (hq : Feature l A Z q) :
    objective (fun t => residual l A Z t + q t) =
    objective (residual l A Z) + objective q := by
  have hc : Continuous (residual l A Z) := by unfold residual gamma; fun_prop
  have h₁ := (hc.norm.pow 2).intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume)
  have h₂ := (continuous_const.mul (hc.inner hq.cont) :
    Continuous (fun t => 2*⟪residual l A Z t,q t⟫)).intervalIntegrable (0:ℝ) 1
      (μ := MeasureTheory.volume)
  have h₃ := (hq.cont.norm.pow 2).intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume)
  simp only [objective,norm_add_sq_real]
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul,orthogonal hl hq,mul_zero,add_zero]

theorem strict_optimal (hl : 0 ≤ l) (hq : Feature l A Z q)
    (hne : ∃ t ∈ Set.Icc (0:ℝ) 1, q t ≠ 0) :
    objective (residual l A Z) < objective (fun t => residual l A Z t + q t) := by
  rw [pythagoras hl hq]
  obtain ⟨t,ht,h⟩ := hne
  exact lt_add_of_pos_right _ (intervalIntegral.integral_pos zero_lt_one
    (hq.cont.norm.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    ⟨t,ht,pow_pos (norm_pos_iff.mpr h) _⟩)
end Feature
end FlowProof

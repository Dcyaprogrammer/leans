import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The directional flow objective after rotation into a covariance eigenbasis. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof

def den (l : ℝ) := l^2 + 40*l + 9
def aOpt (l : ℝ) := 6*(11*l+1) / den l
def cOpt (l : ℝ) := 30*(1-2*l) / den l
def b (l : ℝ) := 1 + 13*(l+1)/den l
def gamma (l t : ℝ) := aOpt l + cOpt l*t

theorem den_pos {l : ℝ} (hl : 0 ≤ l) : 0 < den l := by unfold den; positivity

def noiseLoss (a c : ℝ) := 1 - a - c/3 + a^2/3 + a*c/6 + c^2/30
def timeVar (a c : ℝ) := (a+c)^2/12 + c^2/180
def loss (l a c : ℝ) := noiseLoss a c + l*timeVar a c

/-- Squared feedback error and squared signal error with a free state coefficient d. -/
def risk (l a c d : ℝ) :=
  ∫ t in (0:ℝ)..1, (1-(1-t)*(a+c*t))^2 + l*(d-1-t*(a+c*t))^2

theorem quartic (p q r s u : ℝ) :
    (∫ t in (0:ℝ)..1, p + q*t + r*t^2 + s*t^3 + u*t^4) =
    p + q/2 + r/3 + s/4 + u/5 := by
  let f := fun t : ℝ => p*t + q/2*t^2 + r/3*t^3 + s/4*t^4 + u/5*t^5
  have hd (x : ℝ) : HasDerivAt f (p + q*x + r*x^2 + s*x^3 + u*x^4) x := by
    have h := hasDerivAt_id' x
    convert ((((h.const_mul p).add ((h.pow 2).const_mul (q/2))).add
      ((h.pow 3).const_mul (r/3))).add ((h.pow 4).const_mul (s/4))).add
      ((h.pow 5).const_mul (u/5)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [f]
  ring

theorem risk_eq (l a c d : ℝ) :
    risk l a c d = loss l a c + l*(d-(1+a/2+c/3))^2 := by
  unfold risk
  have h := (quartic ((1-a)^2+l*(d-1)^2) (2*(1-a)*(a-c)-2*l*(d-1)*a)
        ((a-c)^2+2*c*(1-a)+l*(a^2-2*c*(d-1))) (2*c*(a-c)+2*l*a*c) (c^2+l*c^2))
  refine (intervalIntegral.integral_congr ?_).trans (h.trans ?_)
  · intro t _
    dsimp
    ring
  · unfold loss noiseLoss timeVar
    ring

theorem b_eq {l : ℝ} (hl : 0 ≤ l) : b l = 1 + aOpt l/2 + cOpt l/3 := by
  unfold b aOpt cOpt
  field_simp [(den_pos hl).ne']
  ring

theorem stationary {l : ℝ} (hl : 0 ≤ l) :
    (20+5*l)*aOpt l + (5+5*l)*cOpt l = 30 ∧
    (15+15*l)*aOpt l + (6+16*l)*cOpt l = 30 := by
  have h₁ : (20+5*l)*aOpt l + (5+5*l)*cOpt l = 30 := by
    unfold aOpt cOpt
    field_simp [(den_pos hl).ne']
    unfold den
    ring
  have h₂ : (15+15*l)*aOpt l + (6+16*l)*cOpt l = 30 := by
    unfold aOpt cOpt
    field_simp [(den_pos hl).ne']
    unfold den
    ring
  exact ⟨h₁,h₂⟩

set_option maxHeartbeats 600000 in
theorem excess {l : ℝ} (hl : 0 ≤ l) (a c : ℝ) :
    loss l a c - loss l (aOpt l) (cOpt l) =
    ((a-aOpt l)+(c-cOpt l)/4)^2/3 + (c-cOpt l)^2/80 +
       l*timeVar (a-aOpt l) (c-cOpt l) := by
  obtain ⟨h₁,h₂⟩ := stationary hl
  unfold loss noiseLoss timeVar
  linear_combination (a-aOpt l)/30 * h₁ + (c-cOpt l)/90 * h₂

theorem minimum {l : ℝ} (hl : 0 ≤ l) (a c : ℝ) :
    loss l (aOpt l) (cOpt l) ≤ loss l a c := by
  rw [← sub_nonneg, excess hl]
  unfold timeVar
  positivity

/-- Uniqueness concerns feedback. At zero variance, d is unidentifiable. -/
theorem optimum {l : ℝ} (hl : 0 ≤ l) (a c d : ℝ) :
    risk l (aOpt l) (cOpt l) (b l) ≤ risk l a c d ∧
    (risk l a c d = risk l (aOpt l) (cOpt l) (b l) ↔
     a = aOpt l ∧ c = cOpt l ∧ (l = 0 ∨ d = b l)) := by
  rw [risk_eq, risk_eq, ← b_eq hl, sub_self]
  have h := minimum hl a c
  have hp := mul_nonneg hl (sq_nonneg (d-(1+a/2+c/3)))
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    have hz : loss l a c - loss l (aOpt l) (cOpt l) = 0 := by linarith
    rw [excess hl] at hz
    have hvar : 0 ≤ l*timeVar (a-aOpt l) (c-cOpt l) := by unfold timeVar; positivity
    have hc : c = cOpt l := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (c-cOpt l), sq_nonneg ((a-aOpt l)+(c-cOpt l)/4)]))
    subst c
    have ha : a = aOpt l := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (a-aOpt l)]))
    subst a
    refine ⟨rfl, rfl, ?_⟩
    rw [← b_eq hl] at he
    have ht : l*(d-b l)^2 = 0 := by linarith
    exact (mul_eq_zero.mp ht).imp_right (fun hh => sub_eq_zero.mp (sq_eq_zero_iff.mp hh))
  · rintro ⟨rfl, rfl, he⟩
    rw [← b_eq hl]
    rcases he with h0 | h0 <;> rw [h0] <;> ring

theorem fluctuation {l m : ℝ} (hl : 0 ≤ l) (hm : l < m) :
    timeVar (aOpt m) (cOpt m) ≤ timeVar (aOpt l) (cOpt l) := by
  have h₁ := minimum hl (aOpt m) (cOpt m)
  have h₂ := minimum (hl.trans hm.le) (aOpt l) (cOpt l)
  unfold loss at h₁ h₂
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm)
  linarith
end FlowProof

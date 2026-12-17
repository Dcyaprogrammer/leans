import FlowProof.Profile
import Mathlib.Tactic.NormNum

/-! Uniform Euler dynamics of the learned field. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof

/-- Proposition 1, once the freely fitted state forcing is (I+t C)r. -/
def free {E : Type*} [AddCommGroup E] [Module ℝ E] (C : ℕ → E →ₗ[ℝ] E)
    (r : E) (h : ℝ) : ℕ → E
  | 0 => 0
  | j+1 => let m := free C r h j
           m + h • (r + C j (((j:ℝ)*h) • r - m))

theorem free_cancel {E : Type*} [AddCommGroup E] [Module ℝ E] (C : ℕ → E →ₗ[ℝ] E)
    (r : E) (h : ℝ) (j : ℕ) : free C r h j = ((j:ℝ)*h) • r := by
  induction j with
  | zero => simp [free]
  | succ j ih => simp [free, ih, add_mul, add_smul]

theorem gamma_bounds {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < gamma l t ∧ gamma l t ≤ 4 := by
  have hd := den_pos hl
  have eq : gamma l t = (6*(11*l+1)*(1-t) + 6*(l+6)*t)/den l := by
    unfold gamma aOpt cOpt
    ring
  rw [eq]
  constructor
  · apply div_pos _ hd
    nlinarith [mul_nonneg hl (sub_nonneg.mpr ht')]
  · apply (div_le_iff₀ hd).mpr
    unfold den
    nlinarith [mul_nonneg hl ht]

/-- The two coordinates multiply the regression prediction and the Gaussian seed. -/
def response (l : ℝ) (n : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | j+1 => let p := response l n j
           let k := 1 - gamma l ((j:ℝ)/n)/n
           (k*p.1 + b l/n, k*p.2)

def sample (l r z : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => z
  | j+1 => let x := sample l r z n j
           x + (b l*r - gamma l ((j:ℝ)/n)*x)/n

theorem response_eq (l r z : ℝ) (n j : ℕ) :
    sample l r z n j = (response l n j).1*r + (response l n j).2*z := by
  induction j with
  | zero => simp [sample,response]
  | succ j ih => simp only [sample, response, ih]; ring

theorem noise_pos {l : ℝ} (hl : 0 ≤ l) {n : ℕ} (hn : 4 < n)
    (j : ℕ) (hj : j ≤ n) : 0 < (response l n j).2 := by
  induction j with
  | zero => simp [response]
  | succ j ih =>
    have hr : (4:ℝ) < n := by exact_mod_cast hn
    have hn' : (0:ℝ) < n := by linarith
    have hj' : j ≤ n := Nat.le_of_succ_le hj
    have hg := gamma_bounds hl (div_nonneg (Nat.cast_nonneg j) hn'.le)
      ((div_le_one hn').mpr (by exact_mod_cast hj'))
    exact mul_pos (sub_pos.mpr ((div_lt_one hn').mpr (hg.2.trans_lt hr))) (ih hj')

theorem one_amplifies {l : ℝ} (hl : 0 ≤ l) : 1 < (response l 1 1).1 := by
  simp only [response, mul_zero, zero_add, Nat.cast_one, div_one, b]
  exact lt_add_of_pos_right _ (div_pos (by positivity) (den_pos hl))

theorem one_exact : response 0 1 1 = (22/9, 1/3) := by
  norm_num [response, gamma, aOpt, cOpt, b, den]

set_option maxHeartbeats 1000000 in
theorem nine_exact : response 0 9 9 =
    (84938923719732404278 / 109418989131512359209,
     2866274983837890625 / 36472996377170786403) := by
  norm_num [response, gamma, aOpt, cOpt, b, den]

theorem nine_conditions :
    |(response 0 9 9).1| < 1 ∧ ∀ l : ℝ, 0 ≤ l → 0 < (response l 9 9).2 := by
  constructor
  · rw [nine_exact]; norm_num [abs_lt]
  · exact fun _ hl => noise_pos hl (by decide) 9 le_rfl
end FlowProof

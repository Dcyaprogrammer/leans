import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise identities and their transfer to integrals. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof
open scoped RealInnerProductSpace
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tracking_identity (w m : E) (z c noise F : ℝ) :
    ‖z • w - c • w‖^2 - (‖z • m - c • w‖^2 + noise + F) =
    z^2*(‖w‖^2-‖m‖^2) - noise - F - 2*z*c*(‖w‖^2 - ⟪m,w⟫) := by
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

def sat (h z : ℝ) := max (-h) (min h z)
theorem sat_bounds {h : ℝ} (hh : 0 ≤ h) (z : ℝ) :
    0 ≤ z * sat h z ∧ |sat h z| ≤ h := by
  unfold sat
  constructor
  · rcases le_total 0 z with hz | hz
    · exact mul_nonneg hz (le_max_of_le_right (le_min hh hz))
    · exact mul_nonneg_of_nonpos_of_nonpos hz (max_le (neg_nonpos.mpr hh)
        (min_le_of_right_le hz))
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem correction_bounds {h : ℝ} (hh : 0 ≤ h) (z : ℝ)
    {w m : E} (hm : ‖m‖ ≤ ‖w‖) :
    0 ≤ 2*z*sat h z*(‖w‖^2-⟪m,w⟫) ∧
    2*z*sat h z*(‖w‖^2-⟪m,w⟫) ≤ 4*|z| *h*‖w‖^2 := by
  have hi := abs_le.mp ((abs_real_inner_le_norm m w).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg w)))
  have hs := sat_bounds hh z
  have h₁ : z*sat h z ≤ |z| *h := calc
    _ ≤ |z*sat h z| := le_abs_self _
    _ ≤ |z| *h := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
  constructor
  · exact mul_nonneg (by linarith [hs.1]) (by linarith [hi.2])
  · calc
      _ ≤ (2*|z| *h)*(2*‖w‖^2) := mul_le_mul (by linarith) (by linarith [hi.1])
        (by linarith [hi.2]) (by positivity)
      _ = _ := by ring

/-- Orthogonal projectors are used through the identity ⟪Qa,a⟫ = ‖Qa‖². -/
theorem projector {Q P : E →L[ℝ] E} {η : ℝ}
    (hQ : ∀ a, ⟪Q a,a⟫ = ‖Q a‖^2) (hP : ∀ a, ⟪P a,a⟫ = ‖P a‖^2)
    (hη : ‖Q-P‖ ≤ η) (a : E) :
    |‖Q a‖^2-‖P a‖^2| ≤ η*‖a‖^2 := by
  rw [← hQ, ← hP, ← inner_sub_left, ← ContinuousLinearMap.sub_apply]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right ((Q-P).le_of_opNorm_le hη a) (norm_nonneg a)).trans_eq
      (by ring))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Both policies are evaluated with the same query-dependent projector. -/
theorem projector_transfer (Q : Ω → E →L[ℝ] E) (P : E →L[ℝ] E)
    (r f : Ω → E) (η : ℝ) (hQ : ∀ i a, ⟪Q i a,a⟫ = ‖Q i a‖^2)
    (hP : ∀ a, ⟪P a,a⟫ = ‖P a‖^2) (hη : ∀ i, ‖Q i-P‖ ≤ η)
    (hq : Integrable (fun i => ‖Q i (r i)‖^2-‖Q i (f i)‖^2) μ)
    (hp : Integrable (fun i => ‖P (r i)‖^2-‖P (f i)‖^2) μ)
    (he : Integrable (fun i => ‖r i‖^2+‖f i‖^2) μ) :
    |(∫ i, ‖Q i (r i)‖^2-‖Q i (f i)‖^2 ∂μ) - (∫ i, ‖P (r i)‖^2-‖P (f i)‖^2 ∂μ)| ≤
    η * ∫ i, ‖r i‖^2+‖f i‖^2 ∂μ := by
  rw [← integral_sub hq hp, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hq.sub hp).abs (he.const_mul η) ?_)
  intro i
  have hr := abs_le.mp (projector (hQ i) hP (hη i) (r i))
  have hf := abs_le.mp (projector (hQ i) hP (hη i) (f i))
  simp only [Pi.abs_apply, Pi.sub_apply]
  apply abs_le.mpr
  constructor <;> linarith [hr.1,hr.2,hf.1,hf.2]

theorem matched_energy {rN rT fN fT gN gT cost α : ℝ}
    (hr : 0 ≤ rN) (ht : 0 < rT) (hn : fN ≤ gN^2*rN+cost)
    (hg : cost < (gT^2-gN^2)*rN) (hf : gT^2*rT ≤ fT)
    (he : fN+fT = α^2*(rN+rT)) : fN < α^2*rN := by
  have h : fN < gT^2*rN := by linarith
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ rN+rT by linarith)
  linarith [mul_lt_mul_of_pos_right h ht, mul_le_mul_of_nonneg_right hf hr,
    congrArg (fun x : ℝ => x*rN) he]
end FlowProof

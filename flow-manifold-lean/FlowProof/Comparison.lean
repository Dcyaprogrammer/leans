import FlowProof.Rollout
import FlowProof.Stability

/-! The measured comparison. The functions r and f are actual actions on a common
probability space, which may include the seed as well as the start and disturbance. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω} {d : Design}

/-- Evaluation interface. The final two equalities are moment hypotheses on
the reference projector and the unprojected actions, not on the measured gap. -/
structure Evaluation (p : Rollout μ E d) where
  r : ℝ → Ω → E
  f : ℝ → Ω → E
  P : E →L[ℝ] E
  Q : ℝ → Ω → E →L[ℝ] E
  orthQ : ∀ s i a, ⟪Q s i a,a⟫ = ‖Q s i a‖^2
  orthP : ∀ a, ⟪P a,a⟫ = ‖P a‖^2
  tilt : ∀ s i, ‖Q s i - P‖ ≤ d.η
  intQ : ∀ s, Integrable (fun i => ‖Q s i (r s i)‖^2-‖Q s i (f s i)‖^2) μ
  intP : ∀ s, Integrable (fun i => ‖P (r s i)‖^2-‖P (f s i)‖^2) μ
  intE : ∀ s, Integrable (fun i => ‖r s i‖^2+‖f s i‖^2) μ
  fixed : ∀ s, (∫ i, ‖P (r s i)‖^2-‖P (f s i)‖^2 ∂μ) =
    (∫ i, p.refRisk s i ∂μ) - d.noise
  energy : ∀ s, (∫ i, ‖r s i‖^2+‖f s i‖^2 ∂μ) = d.C₀ + d.C₁*s^2

namespace Evaluation
variable {p : Rollout μ E d} (e : Evaluation p)
def off (s : ℝ) :=
  ∫ i, ‖e.Q s i (e.r s i)‖^2 - ‖e.Q s i (e.f s i)‖^2 ∂μ

theorem alignment (s : ℝ) : |e.off s - d.normal s| ≤ d.tilt s := by
  have h := projector_transfer (e.Q s) e.P (e.r s) (e.f s) d.η (e.orthQ s)
    e.orthP (e.tilt s) (e.intQ s) (e.intP s) (e.intE s)
  rw [e.fixed s,(p.reference s).2,add_sub_cancel_right,e.energy s] at h
  exact h

/-- Theorem 2 under the explicit Rollout and Evaluation contracts. -/
theorem equal_error [IsProbabilityMeasure μ] :
    (∀ s : ℝ, 0 ≤ s → d.threshold < s^2 → 0 < e.off s) ∧
    (∃ s : ℝ, 0 < s ∧ p.total s = 0) ∧
    (∀ s : ℝ, 0 ≤ s → p.total s = 0 → d.margin ≤ e.off s ∧ 0 < e.off s) :=
  d.separation e.off p.total (∫ i, p.bound i ∂μ) (integral_nonneg p.bound_nonneg)
    p.total_cont.continuousOn p.total_zero p.correction_estimate (fun s _ => e.alignment s)

end Evaluation

/-- Pathwise consequence for all large sample sizes on a fixed bracket.
The two uniform estimates are inputs here. -/
theorem Rollout.persistence (p : Rollout μ E d) {u : ℝ} (hu : 0 < u) (ht : 0 < p.total u)
    (emp off : ℕ → ℝ → ℝ)
    (hc : ∀ᶠ n in atTop, ContinuousOn (emp n) (Icc 0 u))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc 0 u,
      |emp n s - p.total s| ≤ ε ∧ |off n s - d.normal s| ≤ d.tilt s + ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (∃ s ∈ Ioo 0 u, emp n s = 0) ∧ (∀ s ∈ Icc 0 u, emp n s = 0 → δ ≤ off n s) := by
  have hl : Continuous d.lower := by
    unfold Design.lower Design.normal Design.tilt
    fun_prop
  apply margin_transfer hu p.total_cont.continuousOn hl.continuousOn p.total_zero ht _ emp off hc
  · intro ε hε
    filter_upwards [he ε hε] with n hn
    intro s hs
    refine ⟨(hn s hs).1,?_⟩
    unfold Design.lower
    linarith [(abs_le.mp (hn s hs).2).1]
  · intro s hs h
    exact d.margin_pos.trans_le (d.at_tie (by linarith [(p.correction_estimate s hs.1).1]))
end FlowProof

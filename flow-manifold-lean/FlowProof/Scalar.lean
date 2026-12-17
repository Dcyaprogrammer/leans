import FlowProof.Comparison
import FlowProof.Trajectory
import FlowProof.Euler

/-! A specialization joining the learned gain to the tracking comparison.
Fix one start. The normal axis is exactly aligned. The extra tangent cost F
and independent normal variance ρ² are already averaged over the sampler. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof.Scalar
open MeasureTheory Set
open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def off (μ : Measure Ω) (G : Ω → ℝ) (v k ρ s : ℝ) :=
  (∫ i, (v+s*G i)^2 - (k*(v+s*G i))^2 ∂μ) - ρ^2

def total (μ : Measure Ω) (G : Ω → ℝ) (v k ρ h F s : ℝ) :=
  (∫ i, (v+s*G i-sat h (v+s*G i))^2 -
    (k*(v+s*G i)-sat h (v+s*G i))^2 ∂μ) - ρ^2 - F

/-- No projector bound or risk comparison is assumed in this specialization. -/
theorem crossing {G : Ω → ℝ} (hi : Integrable G μ) (hi₂ : Integrable (fun i => G i^2) μ)
    (hc : (∫ i, G i ∂μ) = 0) (hu : (∫ i, G i^2 ∂μ) = 1)
    {v h k F : ℝ} (hv : |v| ≤ h) (hk : |k| < 1) (hF : 0 < F) (ρ : ℝ) :
    (∀ s, off μ G v k ρ s = (v^2+s^2)*(1-k^2)-ρ^2) ∧
    (∃ s, 0 < s ∧ total μ G v k ρ h F s = 0) ∧
    (∀ s, 0 ≤ s → total μ G v k ρ h F s = 0 → F ≤ off μ G v k ρ s) := by
  have hb : 0 < 1-k^2 := by nlinarith [sq_abs k, abs_nonneg k]
  let d : Design := {
    A := v^2*(1-k^2)-ρ^2, B := 1-k^2, F := F, noise := ρ^2
    η := 0, C₀ := (1+k^2)*v^2+ρ^2, C₁ := 1+k^2
    hA := by linarith [mul_nonneg (sq_nonneg v) hb.le]
    hB := hb, hF := hF, hn := sq_nonneg _, hη := le_rfl
    hC₀ := by positivity
    hC₁ := by positivity
    align := by simpa using hF }
  let p : Rollout μ ℝ d := {
    h := h, hh := (abs_nonneg _).trans hv
    v := fun _ => v, G := G, w := fun _ => 1, m := fun _ => k
    support := fun _ => hv
    contract := fun _ => by simpa using hk.le
    meas := fun s => by
      have hh : Continuous (fun x : ℝ => 2*(v+s*x)*sat h (v+s*x)*(‖(1:ℝ)‖^2-⟪k,(1:ℝ)⟫)) := by
        unfold sat
        fun_prop
      exact hh.comp_aestronglyMeasurable hi.aestronglyMeasurable
    envelope := by
      exact ((((integrable_const |v|).add hi.abs).const_mul 4).mul_const h).mul_const (‖(1:ℝ)‖^2)
    int₀ := integrable_const _
    int₁ := (hi.const_mul v).mul_const _
    int₂ := hi₂.mul_const _
    base := by simp [d,Real.norm_eq_abs,sq_abs]
    centered := by rw [integral_mul_const,integral_const_mul,hc]; ring
    second := by rw [integral_mul_const,hu]; simp [d,Real.norm_eq_abs,sq_abs] }
  have he (s : ℝ) : off μ G v k ρ s = d.normal s := by
    have hf : (fun i => (v+s*G i)^2 - (k*(v+s*G i))^2) = p.refRisk s := by
      funext i
      simp [Rollout.refRisk,Rollout.z,p,Real.norm_eq_abs,sq_abs]
      ring
    unfold off
    rw [hf,(p.reference s).2]
    exact add_sub_cancel_right _ _
  have ht : total μ G v k ρ h F = p.total := by
    funext s
    simp only [total,Rollout.total,Rollout.tracking,Rollout.z,p,d,smul_eq_mul,
      Real.norm_eq_abs,sq_abs,mul_one,mul_comm k]
  have ha (s : ℝ) (_hs : 0 ≤ s) : |off μ G v k ρ s - d.normal s| ≤ d.tilt s := by
    rw [he]
    simp [Design.tilt,d]
  obtain ⟨_,hex,hall⟩ := d.separation (off μ G v k ρ) p.total
    (∫ i, p.bound i ∂μ) (integral_nonneg p.bound_nonneg)
    p.total_cont.continuousOn p.total_zero p.correction_estimate ha
  rw [ht]
  refine ⟨fun s => ?_,hex,fun s hs hz => ?_⟩
  · rw [he]
    dsimp [Design.normal,d]
    ring
  · simpa [Design.margin,d] using (hall s hs hz).1

/-- The ODE specialization discharges contraction using the analytic gain theorem. -/
theorem ode_crossing {G : Ω → ℝ} (hi : Integrable G μ) (hi₂ : Integrable (fun i => G i^2) μ)
    (hc : (∫ i, G i ∂μ) = 0) (hu : (∫ i, G i^2 ∂μ) = 1)
    {v h l F : ℝ} (hv : |v| ≤ h) (hl : 0 ≤ l) (hF : 0 < F) :
    ∃ s, 0 < s ∧ total μ G v (Gain.g l) (Gain.rho l) h F s = 0 ∧
      0 < off μ G v (Gain.g l) (Gain.rho l) s := by
  have hk : |Gain.g l| < 1 := by
    rw [abs_of_pos (Gain.g_range hl).1]
    exact (Gain.g_range hl).2
  obtain ⟨_,⟨s,hs,ht⟩,hall⟩ := crossing hi hi₂ hc hu hv hk hF (Gain.rho l)
  exact ⟨s,hs,ht,hF.trans_le (hall s hs.le ht)⟩
end FlowProof.Scalar

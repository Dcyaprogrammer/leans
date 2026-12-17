import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Section 3. The control comparison after reduction to scalar rollout gaps.
All inequalities are over the reals. The off-manifold gap may be discontinuous. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof
open Set

/-- Parameters in equations (22)–(25). 'noise' is tr(Π⊥ V).
The hypotheses involve the design, not the sign of the measured comparison. -/
structure Design where
  A : ℝ
  B : ℝ
  F : ℝ
  noise : ℝ
  η : ℝ
  C₀ : ℝ
  C₁ : ℝ
  hA : -noise ≤ A
  hB : 0 < B
  hF : 0 < F
  hn : 0 ≤ noise
  hη : 0 ≤ η
  hC₀ : 0 ≤ C₀
  hC₁ : 0 ≤ C₁
  align : η * (C₀ + C₁ * ((F + noise) / B)) < F

namespace Design
variable (d : Design)

def normal (σ : ℝ) := d.A + d.B * σ^2
def tilt (σ : ℝ) := d.η * (d.C₀ + d.C₁ * σ^2)
def lower (σ : ℝ) := d.normal σ - d.tilt σ
def threshold := max 0 (d.η * d.C₀ - d.A) / (d.B - d.η * d.C₁)
def margin := d.F - d.η * (d.C₀ + d.C₁ * ((d.F + d.noise) / d.B))

theorem margin_pos : 0 < d.margin := sub_pos.mpr d.align

theorem slope_pos : 0 < d.B - d.η * d.C₁ := by
  have h : d.η * d.C₁ * (d.F + d.noise) / d.B < d.F := by
    rw [mul_div_assoc, mul_assoc]
    nlinarith [d.align, mul_nonneg d.hη d.hC₀]
  have h' := (div_lt_iff₀ d.hB).mp h
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_right _ (le_of_lt d.hF)
  nlinarith [mul_nonneg (mul_nonneg d.hη d.hC₁) d.hn]

theorem lower_above {σ : ℝ} (h : d.threshold < σ^2) : 0 < d.lower σ := by
  have ht := (div_lt_iff₀ d.slope_pos).mp h
  unfold lower normal tilt
  nlinarith [lt_of_le_of_lt (le_max_right 0 (d.η * d.C₀ - d.A)) ht]

/-- A stronger additive stability estimate also covers approximate ties.
It is obtained by expanding the linear dependence on σ². -/
theorem margin_bound (σ : ℝ) :
    d.margin + (1 - d.η * d.C₁ / d.B) * (d.normal σ - d.F) ≤ d.lower σ := by
  unfold margin lower normal tilt
  have hB := d.hB
  have hp := mul_nonneg (mul_nonneg d.hη d.hC₁) (show 0 ≤ d.A + d.noise by linarith [d.hA])
  field_simp
  apply (div_le_iff₀ hB).mpr
  nlinarith

theorem at_tie {σ : ℝ} (h : d.F ≤ d.normal σ) : d.margin ≤ d.lower σ := by
  have hk : 0 ≤ 1 - d.η * d.C₁ / d.B := by
    apply sub_nonneg.mpr
    exact (div_le_one d.hB).mpr (sub_pos.mp d.slope_pos).le
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hk (sub_nonneg.mpr h)))
    (d.margin_bound σ)

/-- The comparison with the empirical projector in (23). -/
theorem lower_le {off σ : ℝ} (ha : |off - d.normal σ| ≤ d.tilt σ) :
    d.lower σ ≤ off := by
  unfold lower
  linarith [(abs_le.mp ha).1]

/-- If the nonnegative saturation correction grows at most linearly, the
quadratic benefit eventually dominates it. This is a constructive upper bracket. -/
theorem bracket (K : ℝ) (hk : 0 ≤ K) :
    ∃ u : ℝ, 0 < u ∧ 0 < d.normal u - d.F - K * (1 + u) := by
  let u := 1 + (2*K + d.F + d.noise) / d.B
  have hu : 1 ≤ u := by
    exact le_add_of_nonneg_right (div_nonneg (by linarith [d.hF, d.hn]) d.hB.le)
  have he : d.B * u = d.B + (2*K + d.F + d.noise) := by
    dsimp [u]
    rw [mul_add, mul_one, mul_div_cancel₀ _ d.hB.ne']
  have h₁ : (K + d.F + d.noise) * 1 ≤ (K + d.F + d.noise) * u :=
    mul_le_mul_of_nonneg_left hu (by linarith [d.hF, d.hn])
  refine ⟨u, by linarith, ?_⟩
  unfold normal
  nlinarith [congrArg (fun x : ℝ => x * u) he, d.hA,
    mul_pos d.hB (show 0 < u by linarith)]

/-- Theorem 2 at the level of scalar gaps. The signed correction is
normal σ - F - total σ. No continuity of 'off' is assumed. -/
theorem separation (off total : ℝ → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (hc : ContinuousOn total (Ici 0)) (hz : total 0 < 0)
    (hs : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ d.normal σ - d.F - total σ ∧
          d.normal σ - d.F - total σ ≤ K * (1 + σ))
    (ha : ∀ σ : ℝ, 0 ≤ σ → |off σ - d.normal σ| ≤ d.tilt σ) :
    (∀ σ : ℝ, 0 ≤ σ → d.threshold < σ^2 → 0 < off σ) ∧
    (∃ σ : ℝ, 0 < σ ∧ total σ = 0) ∧
    (∀ σ : ℝ, 0 ≤ σ → total σ = 0 → d.margin ≤ off σ ∧ 0 < off σ) := by
  refine ⟨fun σ hσ h => lt_of_lt_of_le (d.lower_above h) (d.lower_le (ha σ hσ)), ?_, ?_⟩
  · obtain ⟨u, hu, h⟩ := d.bracket K hk
    have ht : 0 < total u := by linarith [(hs u hu.le).2]
    obtain ⟨σ, hσ, he⟩ := intermediate_value_Icc hu.le
      (hc.mono Icc_subset_Ici_self) (show (0 : ℝ) ∈ Icc (total 0) (total u) from ⟨hz.le, ht.le⟩)
    refine ⟨σ, lt_of_le_of_ne hσ.1 ?_, he⟩
    intro h0
    subst σ
    linarith
  · intro σ hσ ht
    have bound := d.at_tie (σ := σ) (by linarith [(hs σ hσ).1])
    have hm := bound.trans (d.lower_le (ha σ hσ))
    exact ⟨hm, d.margin_pos.trans_le hm⟩

end Design
end FlowProof

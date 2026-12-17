import Mathlib.Topology.Order.Lattice
import FlowProof.Control

/-! Section 4. A deterministic transfer theorem, applicable path by path.
No continuity of the empirical off-manifold comparison is used. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof
open Set Filter

/-- A minimum on the compact interval provides one tolerance for all roots. -/
theorem margin_transfer {a b : ℝ} (hab : a < b)
    {total lower : ℝ → ℝ} (ht : ContinuousOn total (Icc a b))
    (hl : ContinuousOn lower (Icc a b)) (ha : total a < 0) (hb : 0 < total b)
    (hm : ∀ s ∈ Icc a b, total s = 0 → 0 < lower s)
    (emp off : ℕ → ℝ → ℝ)
    (hc : ∀ᶠ n in atTop, ContinuousOn (emp n) (Icc a b))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc a b, |emp n s - total s| ≤ ε ∧ lower s - ε ≤ off n s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (∃ s ∈ Ioo a b, emp n s = 0) ∧
      (∀ s ∈ Icc a b, emp n s = 0 → δ ≤ off n s) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (ht.abs.sup hl)
  let m := max |total x| (lower x)
  have hp : 0 < m := by
    rcases eq_or_ne (total x) 0 with h|h
    · exact lt_of_lt_of_le (hm x hx h) (le_max_right _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr h) (le_max_left _ _)
  let δ := min (m/2) (min (-total a/2) (total b/2))
  have hd : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have dm : δ ≤ m/2 := min_le_left _ _
  have da : δ ≤ -total a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have db : δ ≤ total b/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hc,hu δ hd] with n hn he
  have h₁ : emp n a < 0 := by linarith [(abs_le.mp (he a ⟨le_rfl,hab.le⟩).1).2]
  have h₂ : 0 < emp n b := by linarith [(abs_le.mp (he b ⟨hab.le,le_rfl⟩).1).1]
  constructor
  · obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc hab.le hn
      (show (0:ℝ) ∈ Icc (emp n a) (emp n b) from ⟨h₁.le,h₂.le⟩)
    exact ⟨s,⟨lt_of_le_of_ne hs.1 (by intro h; subst s; linarith),
      lt_of_le_of_ne hs.2 (by intro h; subst s; linarith)⟩,hs0⟩
  · intro s hs hs0
    have ht' := (he s hs).1
    rw [hs0, zero_sub, abs_neg] at ht'
    have hh : m ≤ max |total s| (lower s) := hmin hs
    have hl' : m ≤ lower s := (le_max_iff.mp hh).resolve_left (by linarith)
    linarith [(he s hs).2]

/-- The two threshold predictions with explicit uniform remainder ε. -/
theorem thresholds {x ν F ε off total : ℝ}
    (ho : |off - (x-ν)| ≤ ε) (ht : |total - (x-ν-F)| ≤ ε) :
    (ν+ε < x → x < ν+F-ε → 0 < off ∧ total < 0) ∧
    (total = 0 → |off - F| ≤ 2*ε) := by
  obtain ⟨ha,hb⟩ := abs_le.mp ho
  obtain ⟨hc,hd⟩ := abs_le.mp ht
  constructor
  · intro h k
    constructor <;> linarith
  · intro h
    apply abs_le.mpr
    constructor <;> linarith

end FlowProof

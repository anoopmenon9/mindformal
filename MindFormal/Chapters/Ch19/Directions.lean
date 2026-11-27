import MindFormal.Chapters.Ch19.Aware

set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set

/-- AS1.4 including both clipping branches. A target strictly rises exactly
when its complete share rises and the final share clears the cutoff. -/
theorem clipped_increase_iff (share share' g : ℝ) :
    max (share - g) 0 < max (share' - g) 0 ↔ share < share' ∧ g < share' := by
  constructor
  · intro h
    have ha : 0 < max (share' - g) 0 := (le_max_right _ _).trans_lt h
    have hb : g < share' := by
      have := (lt_max_iff.mp ha).resolve_right (lt_irrefl 0)
      linarith
    rw [max_eq_left (by linarith : 0 ≤ share' - g)] at h
    exact ⟨by linarith [le_max_left (share - g) 0], hb⟩
  · rintro ⟨h,hg⟩
    rw [max_eq_left (by linarith : 0 ≤ share' - g), max_lt_iff]
    constructor <;> linarith

/-- The complete numerator/pool price decides a strict share increase. -/
theorem share_increase_iff {J P dJ dP : ℝ} (hP : 0 < P) (hP' : 0 < P + dP) :
    J / P < (J + dJ) / (P + dP) ↔ J * dP < P * dJ := by
  rw [← sub_pos, SupportRead.share_change J P dJ dP hP.ne' hP'.ne',
    lt_div_iff₀ (mul_pos hP hP')]
  constructor <;> intro h <;> nlinarith

/-- AS1.4 at two complete support states, with all competitors present.
The bar-excess direction is its own support change minus the whole-pool
price. It is a drift-at-the-bar test; awareness still uses its history. -/
theorem excess_change {C : Type*} [Fintype C] (σ g bar : ℝ)
    (J J' : C → ℝ) (i : C) :
    SupportRead.excess σ g J' bar i - SupportRead.excess σ g J bar i =
      (J' i - J i) - (g + bar) * (pool σ J' - pool σ J) := by
  unfold SupportRead.excess
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Complete same-instance comparisons on an actual continuation: a later
instant has a strictly larger target iff its full share increases and clears
the cutoff. The comparison does not hold the writers or returns between times. -/
theorem target_direction_own_floor_corner (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (s t : ℝ) (i : Fin N) :
    (E.supportHistory ω).target i s < (E.supportHistory ω).target i t ↔
      (E.supportHistory ω).J s i / E.supportPool ω s <
        (E.supportHistory ω).J t i / E.supportPool ω t ∧
      (E.supportHistory ω).data.activity.g <
        (E.supportHistory ω).J t i / E.supportPool ω t := by
  exact clipped_increase_iff _ _ _

/-- The recipient's complete path difference, including both realized
innovations and regulators, decides entry and displacement. -/
theorem changed_membership_own_floor_corner (E E' : StateExperiment Ω N n T Λ J)
    (ω : Ω) (bar t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    (i ∉ E.aware ω t bar ∧ i ∈ E'.aware ω t bar ↔
      margin E ω bar t i < 0 ∧ 0 ≤ margin E' ω bar t i) ∧
    (i ∈ E.aware ω t bar ∧ i ∉ E'.aware ω t bar ↔
      margin E' ω bar t i < 0 ∧ 0 ≤ margin E ω bar t i) := by
  refine ⟨entry_between_continuations_own_floor_corner E E' ω bar t ht i, ?_⟩
  exact and_comm.trans (entry_between_continuations_own_floor_corner E' E ω bar t ht i)

end
end MindFormal.Awareness

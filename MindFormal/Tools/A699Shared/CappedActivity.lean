import MindFormal.Tools.A699Shared.ReflectedStop
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*}

theorem cappedLevelHit_zero_of_aware {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {α : ℝ} {H : ℝ≥0}
    (hc : Continuous fun t ↦ X t ω) (h0 : α ≤ X 0 ω) : cappedLevelHit X α H ω = 0 := by
  apply le_antisymm _ bot_le
  apply WithTop.coe_le_coe.mp
  rw [coe_cappedLevelHit]
  exact (min_le_left _ _).trans ((levelHit_le_iff hc α 0).mpr ⟨0, le_rfl, h0⟩)

theorem cappedLevelHit_contact_ge {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {α : ℝ} {H : ℝ≥0}
    (hc : Continuous fun t ↦ X t ω) (hh : ∃ t ≤ H, α ≤ X t ω) :
    α ≤ X (cappedLevelHit X α H ω) ω := by
  by_cases h0 : X 0 ω ≤ α
  · exact (cappedLevelHit_contact hc h0 hh).ge
  · rw [cappedLevelHit_zero_of_aware hc (le_of_not_ge h0)]
    exact le_of_not_ge h0

/-- A stopped read of the actual activity, with an initially aware value
represented at the awareness boundary. This preserves the closed-hit event;
it is only a stopped observation and never changes the native process. -/
def cappedActivity (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (H : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (X (min t (cappedLevelHit X α H ω)) ω) α

theorem cappedActivity_continuous {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {H : ℝ≥0}
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (ω : Ω) :
    Continuous fun t ↦ cappedActivity X α H t ω :=
  ((hc ω).comp (continuous_id.min continuous_const)).min continuous_const

theorem cappedActivity_zero (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (H : ℝ≥0) (ω : Ω) :
    cappedActivity X α H 0 ω = min (X 0 ω) α := by simp [cappedActivity]

theorem cappedActivity_range {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {H : ℝ≥0}
    (hα : 0 ≤ α) {ω : Ω} (hx : ∀ t, 0 ≤ X t ω) (t : ℝ≥0) :
    cappedActivity X α H t ω ∈ Icc 0 α :=
  ⟨le_min (hx _) hα, min_le_right _ _⟩

theorem cappedActivity_increment {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {H : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ X t ω) (t : ℝ≥0) :
    cappedActivity X α H t ω - cappedActivity X α H 0 ω =
      X (min t (cappedLevelHit X α H ω)) ω - X 0 ω := by
  rw [cappedActivity_zero]
  by_cases h0 : X 0 ω ≤ α
  · rw [cappedActivity, min_eq_left (cappedLevelHit_before_le hc h0 (min_le_right _ _)),
      min_eq_left h0]
  · simp only [cappedActivity, cappedLevelHit_zero_of_aware hc (le_of_not_ge h0),
      min_zero, sub_self]

theorem cappedActivity_before {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {H : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ X t ω) {t : ℝ≥0} (ht : 0 < t)
    (hτ : t ≤ cappedLevelHit X α H ω) : cappedActivity X α H t ω = X t ω := by
  have h0 : X 0 ω ≤ α := by
    by_contra hn
    rw [cappedLevelHit_zero_of_aware hc (le_of_not_ge hn)] at hτ
    exact (not_le_of_gt ht) hτ
  rw [cappedActivity, min_eq_left hτ, min_eq_left (cappedLevelHit_before_le hc h0 hτ)]

theorem cappedActivity_hit_iff {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {H S : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ X t ω) (hSH : S ≤ H) :
    (∃ t ≤ S, α ≤ cappedActivity X α H t ω) ↔ ∃ t ≤ S, α ≤ X t ω := by
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨min t (cappedLevelHit X α H ω), (min_le_left _ _).trans ht,
      hx.trans (min_le_left _ _)⟩
  · rintro ⟨t, ht, hx⟩
    have hτ : cappedLevelHit X α H ω ≤ t := by
      apply WithTop.coe_le_coe.mp
      rw [coe_cappedLevelHit]
      exact (min_le_left _ _).trans ((levelHit_le_iff hc α t).mpr ⟨t, le_rfl, hx⟩)
    refine ⟨cappedLevelHit X α H ω, hτ.trans ht, ?_⟩
    simp only [cappedActivity, min_self]
    exact le_min (cappedLevelHit_contact_ge hc ⟨t, ht.trans hSH, hx⟩) le_rfl

theorem cappedActivity_stop {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {H : ℝ≥0}
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (ω : Ω) :
    cappedLevelHit (cappedActivity X α H) α H ω = cappedLevelHit X α H ω := by
  by_cases hh : ∃ t ≤ H, α ≤ X t ω
  · have hy := (cappedActivity_hit_iff (hc ω) le_rfl).mpr hh
    apply le_antisymm
    · apply WithTop.coe_le_coe.mp
      rw [coe_cappedLevelHit]
      apply (min_le_left _ _).trans
      apply (levelHit_le_iff (cappedActivity_continuous hc ω) α _).mpr
      refine ⟨_, le_rfl, ?_⟩
      simp only [cappedActivity, min_self]
      exact le_min (cappedLevelHit_contact_ge (hc ω) hh) le_rfl
    · have hx := (cappedActivity_hit_iff (hc ω)
        (cappedLevelHit_le (cappedActivity X α H) α H ω)).mp
          ⟨_, le_rfl, cappedLevelHit_contact_ge (cappedActivity_continuous hc ω) hy⟩
      apply WithTop.coe_le_coe.mp
      rw [coe_cappedLevelHit]
      exact (min_le_left _ _).trans ((levelHit_le_iff (hc ω) α _).mpr hx)
  · rw [cappedLevelHit_eq_of_no_hit (hc ω) hh,
      cappedLevelHit_eq_of_no_hit (cappedActivity_continuous hc ω)
        (mt (cappedActivity_hit_iff (hc ω) le_rfl).mp hh)]

variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

theorem stoppedAt_adapted {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun t ↦ X t ω)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    StronglyAdapted ℱ (fun t ω ↦ X (min t (τ ω)) ω) := by
  have he : (fun t ω ↦ X (min t (τ ω)) ω) = stoppedProcess X
      (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min]
    rfl
  rw [he]
  exact ha.stoppedProcess hc hτ

theorem cappedActivity_adapted {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {H : ℝ≥0}
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun t ↦ X t ω) :
    StronglyAdapted ℱ (cappedActivity X α H) := by
  have hs := stoppedAt_adapted ha hc (isStoppingTime_cappedLevelHit ha hc α H)
  intro t
  exact (continuous_id.min (continuous_const (y := α))).comp_stronglyMeasurable (hs t)

end
end MindFormal.A699Shared

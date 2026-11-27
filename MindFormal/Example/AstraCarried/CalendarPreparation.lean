import MindFormal.Example.AstraCarried.CalendarInnovation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory AccessibleOutcome CoholdingCertificate
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Native guard clearance is proved from the constructed activity
schedule. Focus is unqualified by Y = 0; the action bar is three. -/
theorem calendar_guards (C : Calendar N) (P : Parameters) {e X δ : ℝ}
    (he : 0 < e) (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) {x : ℝ → Fin N → ℝ} {W : ℝ → RelationBank N}
    (hx : Continuous x) (hW : Continuous W)
    (hxB : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, x t i ≤ X) (hXδ : X + δ < 3)
    (t : HorizonTime H) (z : PhysicalState N 1 Unit Unit)
    (hz : ‖z.val - calendarPath H P x W hx hW t‖ < δ) (c : Bool) (i : Fin N) :
    (C.setting (n := 1) (by omega) P e he G hG H).deterministic.guard c z i < 0 := by
  change (mind N 1 (by omega) P e).reads.guards c z i < 0
  cases c
  · have hc := (norm_le_pi_norm
      (z.val - calendarPath H P x W hx hW t) (.inr (.inl i))).trans_lt hz
    change |mindActivity z.val i - x t i| < δ at hc
    have hxi := hxB t t.property i
    have hg : (mind N 1 (by omega) P e).reads.guards false z i =
        mindActivity z.val i - 3 := by
      simp [mind, data, RationalMind.toInstance, PhysicalNativeReads.guards,
        RationalMind.readMap, linearRead, physicalReadState]
    rw [hg]
    linarith [(abs_lt.mp hc).2]
  · exact focus_guard_negative N 1 (by omega) P e z i

/-- Build the activity-only deterministic certificate from full II/D4,
not from an acquired matrix or a successful stochastic event. -/
def calendarPreparation (C : Calendar N) (P : Parameters) {e X δ : ℝ}
    (he : 0 < e) (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) {x : ℝ → Fin N → ℝ} {W : ℝ → RelationBank N}
    (U : Fin N → ℝ) (hC : ∀ t ∈ Icc (0 : ℝ) H, C.input t = U)
    {L : ℝ≥0} (hx : ∀ i, LipschitzWith L (fun t ↦ x t i))
    (hW : Continuous W) (hx₀ : x 0 = 0) (hW₀ : W 0 = 0)
    (hX : 0 ≤ X) (hxB : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, x t i ∈ Icc 0 X)
    (hU : ∀ i, 0 ≤ U i) (hδ : 0 < δ) (hXδ : X + δ < 3)
    (hWeq : ∀ t ∈ Icc (0 : ℝ) H, W t = ∫ s in (0 : ℝ)..t,
      calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s)) :
    Preparation (C.setting (n := 1) (by omega) P e he G hG H) where
  path := calendarPath H P x W (continuous_pi fun i ↦ (hx i).continuous) hW
  physical := fun t ↦ calendarState_physical P W
    (continuous_pi fun i ↦ (hx i).continuous) hX t.property hxB
  initial := calendarState_zero P hx₀ hW₀
  control := calendarRawControl P x W U
  ac := calendarRawControl_ac P U hx hW H
  zero := calendarRawControl_zero P x W U
  energy := calendarRawControl_memLp P U hx hW H
  activities := activityCoordinates N
  only_activity := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, rfl⟩
  unforced := calendarRawControl_nonactivity P x W U
  innovation := calendarPath_innovation H P he G hG U C hC
    (continuous_pi fun i ↦ (hx i).continuous) hW hx₀ hX hxB hU hWeq
  B := ‖calendarPath H P x W (continuous_pi fun i ↦ (hx i).continuous) hW‖
  B_nonneg := norm_nonneg _
  bounded := ContinuousMap.norm_coe_le_norm _
  clearance := δ
  clearance_pos := hδ
  guards := calendar_guards C P he G hG H
    (continuous_pi fun i ↦ (hx i).continuous) hW (fun t ht i ↦ (hxB t ht i).2) hXδ

/-- A primitive finite Lipschitz display constructs the complete bank
from zero, its carried D4 trace, and a positive native price on the very
same calendar. Its future input after H is unrestricted by this theorem. -/
theorem native_calendar_from_plain (C : Calendar N) (P : Parameters) {e X δ : ℝ}
    (he : 0 < e) (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH : 0 < H) (x : ℝ → Fin N → ℝ)
    (U : Fin N → ℝ) (hC : ∀ t ∈ Icc (0 : ℝ) H, C.input t = U)
    {L : ℝ≥0} (hx : ∀ i, LipschitzWith L (fun t ↦ x t i)) (hx₀ : x 0 = 0)
    (hX : 0 ≤ X) (hxB : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, x t i ∈ Icc 0 X)
    (hU : ∀ i, 0 ≤ U i) (hδ : 0 < δ) (hXδ : X + δ < 3) :
    ∃ W : ℝ → RelationBank N, ∃ hW : Continuous W,
      W 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) H, W t = ∫ s in (0 : ℝ)..t,
        calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s)) ∧
      ∃ D : Preparation (C.setting (n := 1) (by omega) P e he G hG H),
        D.path = calendarPath H P x W (continuous_pi fun i ↦ (hx i).continuous) hW ∧
        D.clearance = δ ∧ ∃ b : ℝ, 0 < b ∧ 0 < D.price _ (fun _ ↦ e) b ∧
          D.price _ (fun _ ↦ e) b ≤
            G.μ.real (nativeCorridor (C.setting (n := 1) (by omega) P e he G hG H)
              D.path δ) := by
  have hxc : Continuous x := continuous_pi fun i ↦ (hx i).continuous
  have hr := calendarTrace_continuous P hxc
  obtain ⟨W, hW, hW₀, hWeq, _, _⟩ := calendar_bank_exists P H.coe_nonneg hX hX
    (norm_nonneg U) x (calendarTrace P x) (fun _ ↦ U) hxc hr continuous_const
    (fun t ht i ↦ by rw [abs_of_nonneg (hxB t ht i).1]; exact (hxB t ht i).2)
    (fun t ht i ↦ by
      have hi := calendarTrace_bounds P hxc hX ht hxB i
      rw [abs_of_nonneg hi.1]; exact hi.2)
    (fun _ _ i ↦ norm_le_pi_norm U i) 0
  have heq : ∀ t ∈ Icc (0 : ℝ) H, W t = ∫ s in (0 : ℝ)..t,
      calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s) := by
    intro t ht
    simpa only [zero_add] using hWeq t ht
  let D := calendarPreparation C P he G hG H U hC hx hW hx₀ hW₀ hX hxB hU hδ hXδ heq
  refine ⟨W, hW, hW₀, heq, D, rfl, rfl, ?_⟩
  exact D.positive_price _ hH (fun _ ↦ e) (fun _ ↦ he) (scalarLoading_apply N 1 he)

end
end MindFormal.AstraCarried

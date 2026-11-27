import MindFormal.Chapters.Ch19.Meaning
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Either computed comparison margin; true selects the upper one. -/
def comparisonMargin {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} (C : LoadComparison B) (bar : ℝ) (upper : Bool) (t : ℝ)
    (i : Fin N) : ℝ :=
  C.reference i t + (if upper then C.activityError i t else -C.activityError i t) - bar

theorem comparisonMargin_continuous {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} (C : LoadComparison B) (bar : ℝ) (upper : Bool) (i : Fin N) :
    Continuous (fun t : ℝ≥0 ↦ comparisonMargin C bar upper t i) := by
  unfold comparisonMargin LoadComparison.reference LoadComparison.activityError
    piecewiseComparison comparisonWeight
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

def comparisonFirstRole {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} (C : Ω → LoadComparison B) (bar : ℝ) (upper : Bool)
    (role : Role) (cue : Fin N) (carriers : Finset (Fin N)) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (i : roleCarriers role cue carriers) ↦
    roleGuard role cue (comparisonMargin (C ω) bar upper t) i) (fun _ ↦ 0)

theorem comparisonGuard_continuous {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} (C : LoadComparison B) (bar : ℝ) (upper : Bool)
    (role : Role) (cue i : Fin N) :
    Continuous (fun t : ℝ≥0 ↦ roleGuard role cue (comparisonMargin C bar upper t) i) := by
  cases role
  · exact comparisonMargin_continuous C bar upper cue
  · exact comparisonMargin_continuous C bar upper i
  · exact (comparisonMargin_continuous C bar upper cue).min
      (comparisonMargin_continuous C bar upper i)

theorem roleGuard_mono {C : Type*} (role : Role) (cue : C) {m m' : C → ℝ}
    (hm : ∀ i, m i ≤ m' i) (i : C) :
    roleGuard role cue m i ≤ roleGuard role cue m' i := by
  cases role
  · exact hm cue
  · exact hm i
  · exact min_le_min (hm cue) (hm i)

/-- AS2.2's reference first-time bracketing on the enclosure window. The
cap is explicit: no comparison beyond the certified horizon is inferred.
The reference margins and their continuity are computed from primitive loads. -/
theorem firstRole_bracket_event {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : Ω → LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ)
    (role : Role) (cue : Fin N) (carriers : Finset (Fin N)) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        min (comparisonFirstRole C bar true role cue carriers ω) (H : WithTop ℝ≥0) ≤
          min (firstRole E role cue carriers bar ω) (H : WithTop ℝ≥0) ∧
        min (firstRole E role cue carriers bar ω) (H : WithTop ℝ≥0) ≤
          min (comparisonFirstRole C bar false role cue carriers ω) (H : WithTop ℝ≥0) ∧
        (firstRole E role cue carriers bar ω ≤ H →
          comparisonFirstRole C bar true role cue carriers ω ≤
            firstRole E role cue carriers bar ω) ∧
        (comparisonFirstRole C bar false role cue carriers ω ≤ H →
          firstRole E role cue carriers bar ω ≤
            comparisonFirstRole C bar false role cue carriers ω) := by
  obtain ⟨good, hm, hmass, he⟩ := meaning_enclosure_own B C hH bar
  refine ⟨good, hm, hmass, ?_⟩
  intro ω hω
  have hs (s : ℝ≥0) (hs : s ≤ H) (i : Fin N) :=
    he ω hω s ⟨s.coe_nonneg, by exact_mod_cast hs⟩ i
  refine ⟨?_,?_,?_,?_⟩
  · apply nativeTime_mono_capped
      (fun i : roleCarriers role cue carriers ↦ roleGuard_continuous E ω role cue i bar)
      (fun i : roleCarriers role cue carriers ↦
        comparisonGuard_continuous (C ω) bar true role cue i)
    intro s hst i
    apply roleGuard_mono
    intro j
    have h := (hs s hst j).2
    rw [margin_eq_activity E ω bar s.coe_nonneg] at h
    exact h
  · apply nativeTime_mono_capped
      (fun i : roleCarriers role cue carriers ↦
        comparisonGuard_continuous (C ω) bar false role cue i)
      (fun i : roleCarriers role cue carriers ↦ roleGuard_continuous E ω role cue i bar)
    intro s hst i
    apply roleGuard_mono
    intro j
    have h := (hs s hst j).1
    rw [margin_eq_activity E ω bar s.coe_nonneg] at h
    simpa only [comparisonMargin, Bool.false_eq_true, ite_false, sub_eq_add_neg] using h
  · intro hhit
    apply nativeTime_mono_on_hit
      (fun i : roleCarriers role cue carriers ↦ roleGuard_continuous E ω role cue i bar)
      (fun i : roleCarriers role cue carriers ↦
        comparisonGuard_continuous (C ω) bar true role cue i) ?_ hhit
    intro s hst i
    apply roleGuard_mono
    intro j
    have h := (hs s hst j).2
    rw [margin_eq_activity E ω bar s.coe_nonneg] at h
    exact h
  · intro hhit
    apply nativeTime_mono_on_hit
      (fun i : roleCarriers role cue carriers ↦
        comparisonGuard_continuous (C ω) bar false role cue i)
      (fun i : roleCarriers role cue carriers ↦ roleGuard_continuous E ω role cue i bar) ?_ hhit
    intro s hst i
    apply roleGuard_mono
    intro j
    have h := (hs s hst j).1
    rw [margin_eq_activity E ω bar s.coe_nonneg] at h
    simpa only [comparisonMargin, Bool.false_eq_true, ite_false, sub_eq_add_neg] using h

end
end MindFormal.Awareness

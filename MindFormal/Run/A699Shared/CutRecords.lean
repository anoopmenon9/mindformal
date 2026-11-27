import MindFormal.Run.A699Shared.CutReflection
import MindFormal.Run.A699Shared.OnsetPulse
import MindFormal.Run.GroupsWorld.StoppedHistory
set_option linter.style.header false
set_option maxSynthPendingDepth 8

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- Actual complete IV/V records at an arbitrary finite stopping cut
are known at that cut. This derives the statement for the supplied native
experiment itself, with its two inherited release clocks. -/
theorem cut_records_knownAt {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    KnownAt ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) (emptyGroupClocks A N)
      (fun ω ↦ r.records (τ ω) ω) := by
  intro t
  have hm : Measurable[ℱ t] (fun ω ↦ min (τ ω : WithTop ℝ≥0) t) :=
    (hτ.min_const t).measurable_of_le fun _ ↦ min_le_right _ _
  have hr := r.measurable_records t
  have hv a c : Measurable[ℱ t] (fun ω ↦ (r.records t ω a c).val) := by
    have he : Measurable (fun h : GroupClockHistories A N ↦ (h a c).val) :=
      measurable_subtype_coe.comp ((measurable_pi_apply c).comp (measurable_pi_apply a))
    exact he.comp hr
  have hq a c : Measurable[ℱ t] (fun ω ↦
      (⟨censorHistory (min (τ ω : WithTop ℝ≥0) t) (r.records t ω a c).val,
        censorHistory_chronological _ (r.records t ω a c).property⟩ :
          {h : FiniteActionHistory (Fin (N a)) // ChronologicalHistory h})) :=
    (measurable_censorHistory.comp (hm.prodMk (hv a c))).subtype_mk
  have hc : Measurable[ℱ t] (fun ω a c ↦
      (⟨censorHistory (min (τ ω : WithTop ℝ≥0) t) (r.records t ω a c).val,
        censorHistory_chronological _ (r.records t ω a c).property⟩ :
          {h : FiniteActionHistory (Fin (N a)) // ChronologicalHistory h})) := by
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦ hq a c
  have he : (fun ω ↦ if (τ ω : WithTop ℝ≥0) ≤ t then r.records (τ ω) ω
      else emptyGroupClocks A N) =
      fun ω ↦ if (τ ω : WithTop ℝ≥0) ≤ t then
        (fun a c ↦ (⟨censorHistory (min (τ ω : WithTop ℝ≥0) t)
          (r.records t ω a c).val,
          censorHistory_chronological _ (r.records t ω a c).property⟩ :
            {h : FiniteActionHistory (Fin (N a)) // ChronologicalHistory h}))
        else emptyGroupClocks A N := by
    funext ω
    split_ifs with h
    · rw [min_eq_left h]
      exact funext fun a ↦ r.records_prefix (WithTop.coe_le_coe.mp h) ω a
    · rfl
  change Measurable[ℱ t] (fun ω ↦ if (τ ω : WithTop ℝ≥0) ≤ t then
    r.records (τ ω) ω else emptyGroupClocks A N)
  rw [he]
  exact hc.ite (hτ t) measurable_const

theorem cut_records_measurable {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun ω ↦ r.records (τ ω) ω) :=
  knownAt_measurable_finite hτ (cut_records_knownAt r hτ)

/-- Strict preparatory action or focus records are measurable at the
full onset information. The output excludes an onset mark even though the
full stopped information can know it; record ownership and conditioning
information are deliberately separate. -/
theorem strict_cut_records_measurable {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (a : A) (c : Bool) :
    Measurable[hτ.measurableSpace] (fun ω ↦
      actionPast (τ ω) (r.records (τ ω) ω a c).val) := by
  have ht : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have he : Measurable (fun h : GroupClockHistories A N ↦ (h a c).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply c).comp (measurable_pi_apply a))
  have hr := he.comp (cut_records_measurable r hτ)
  exact actionPast_measurable.comp ((measurable_coe_nnreal_real.comp ht).prodMk hr)

/-- Each separate release duration is computed from its own strict
record and its own inherited release, and is measurable at onset. -/
theorem cut_release_measurable {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (a : A) (c : Bool) :
    Measurable[hτ.measurableSpace] (fun ω ↦
      RetainedClock.remainingRelease (τ ω) ((r.member a).pause c) (r.release a ω c)
        (actionPast (τ ω) (r.records (τ ω) ω a c).val)) := by
  have ht : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hz := (isStoppingTime_const ℱ (0 : ℝ≥0)).measurableSpace_mono hτ
    (fun ω ↦ WithTop.coe_le_coe.mpr (show 0 ≤ τ ω from zero_le))
  rw [IsStoppingTime.measurableSpace_const] at hz
  have hr := ((measurable_pi_apply c).comp (r.release_measurable a)).mono hz le_rfl
  exact (RetainedClock.remainingRelease_joint_measurable ((r.member a).pause c)).comp
    (((measurable_coe_nnreal_real.comp ht).prodMk hr).prodMk
      (strict_cut_records_measurable r hτ a c))

end
end MindFormal.A699Shared

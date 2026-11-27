import MindFormal.Example.A695GamesRoles.NativeControls

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair RetainedCalendar
open scoped NNReal

theorem focus_score (a : Fin 2) (K : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (z : State) (hz : PhysicalMindState z) (i : Fin 7) :
    (mind a K epsilon he).reads.scores true (physicalRetract z) i=
      mindActivity z i+epsilon^6*(mindValue z i 0 ()-mindValue z i 1 ()) := by
  simp only [PhysicalNativeReads.scores,mind,withFunctions,RationalMind.toInstance,
    groupData,data,ContinuousMap.coe_mk,ite_true]
  change A630GameLearning.Source.attention (epsilon^6)
    (mindActivity (physicalRetract z).val i,mindValue (physicalRetract z).val i)=_
  rw [physicalRetract_of_physical hz]
  norm_num [A630GameLearning.Source.attention,A640SharedReports.Source.output]

def firstFocus (a : Fin 2) : Fin 7 := if a=0 then 4 else 1

theorem initial_focus (a : Fin 2) (K : ℕ) {epsilon : ℝ} (he : 0 < epsilon) (arm : Bool) :
    0 ≤ (mind a K epsilon he).reads.guards true (physicalRetract (start arm a)) (firstFocus a) ∧
    ∀ j,j ≠ firstFocus a →
      (mind a K epsilon he).reads.scores true (physicalRetract (start arm a)) j <
        (mind a K epsilon he).reads.scores true (physicalRetract (start arm a)) (firstFocus a) := by
  constructor
  · rw [focus_guard _ _ _ _ _ (start_physical arm a)]
    fin_cases a <;> cases arm <;>
      norm_num [firstFocus,start,mindActivity,mindValue,focalStart,partnerStart,predictionStart,forecast]
    all_goals nlinarith [pow_pos he 6]
  · intro j hj
    rw [focus_score _ _ _ _ _ (start_physical arm a),focus_score _ _ _ _ _ (start_physical arm a)]
    fin_cases a <;> cases arm <;> fin_cases j <;>
      norm_num [firstFocus,start,mindActivity,mindValue,focalStart,partnerStart,predictionStart,forecast] at *
    all_goals nlinarith [pow_pos he 6]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {K : ℕ} {hK : 0 < K} {arm : Bool} {epsilon : ℝ} {he : 0 < epsilon}
    {r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB}
    {L : r.Regulator} {ω : Ω} {a : Fin 2}

/-- Native attention fires at the entering preparation. Its entire
subsequent positive pulse stream was already charged in both writers. -/
theorem SamplePath.focus (P : SamplePath L ω a) :
    ((complete L).observed.records (nativeHorizon epsilon he) ω a true).val.val 0=
      (0,Sum.inl (firstFocus a)) := by
  let E := complete L
  let H := nativeHorizon epsilon he
  have h0 : (0:ℝ)∈Icc 0 (H:ℝ) := ⟨le_rfl,H.coe_nonneg⟩
  have hg := A678NativeEncounter.guard_at E H ω a true h0
  have hs := A678NativeEncounter.score_at E H ω a true h0
  rw [← P.state 0,P.initial] at hg hs
  have hc := initial_focus a K he arm
  have hm : E.observed.RaceMargin H ω a true 0 (firstFocus a) 0 0 := by
    refine ⟨?_,H.coe_nonneg,?_,?_,?_⟩
    · rw [A678NativeEncounter.release_zero]
      exact le_rfl
    · intro t ht htl
      rw [A678NativeEncounter.release_zero] at ht
      change 0 ≤ t at ht
      exact (not_lt_of_ge ht htl).elim
    · rw [hg]
      exact hc.1
    · intro t ht j hj _
      have ht0 : t=0 := le_antisymm ht.2 ht.1
      subst t
      rw [hg,hs]
      exact ⟨hc.1,hc.2 j hj⟩
  obtain ⟨t,ht,hm⟩ := hm.native_mark
  simpa only [le_antisymm ht.2 ht.1] using hm

end
end MindFormal.A695GamesRoles.Learner

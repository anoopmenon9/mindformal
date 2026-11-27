import MindFormal.Example.ReadWitnessArithmetic
import MindFormal.Equations.NativeComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReadWitness
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {σ g α : ℚ} {W : Fin 4 → Fin 4 → ℚ} {v : Fin 4 → Fin 2 → ℚ} {race : Bool}
variable (hD : (data σ g α W v race).Admissible)
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
variable (u : Fin 4 → ℚ) (hu : ∀ i, 0 ≤ u i)

/-- Every read starts from exactly zero activity on the original own run. -/
theorem zero_start (ω : Ω) (i : Fin 4) :
    ((experiment hD G hG u hu).supportHistory ω).x 0 i = 0 := by
  change mindActivity (((experiment hD G hG u hu).supportHistory ω).state 0) i = 0
  have he : ((experiment hD G hG u hu).supportHistory ω).state 0 =
      ((experiment hD G hG u hu).start.state ω).val := physicalGlobal_state_zero _
  rw [he]
  change ((0 : ℚ) : ℝ) = 0
  norm_num

/-- At any certified aware time the original attention search has already
fired. Its guard and fixed priority are the native ones, with no held focus. -/
theorem attention_by {ω : Ω} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) (i : Fin 4)
    (aware : (α : ℝ) ≤ ((experiment hD G hG u hu).supportHistory ω).x t i) :
    ∃ s ∈ Icc (0 : ℝ) t, ∃ j,
      (experiment hD G hG u hu).supportRecord 10 true 0 ω = (s, Sum.inl j) := by
  let E := experiment hD G hG u hu
  let S := (E.supportHistory ω).native 10 true
  have htime : t ∈ Icc (S.release 0) 10 := by simpa [S.initial_release] using ht
  have hq : 0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath t) i := by
    have ha (z : NativeReadState 2 Unit) : (mind hD).reads.attention z = 0 := by
      norm_num [mind,RationalMind.toInstance,data,RationalMind.readMap,linearRead_apply]
    change 0 ≤ min (((E.supportHistory ω).x t i) - (α : ℝ))
      ((mind hD).reads.attention (physicalReadState i ((E.supportHistory ω).realPath t)) -
        (mind hD).reads.attentionBar)
    rw [ha]
    change 0 ≤ min (((E.supportHistory ω).x t i) - (α : ℝ)) (0 - ((0 : ℚ) : ℝ))
    norm_num only [Rat.cast_zero]
    exact le_min (sub_nonneg.mpr aware) (by norm_num)
  obtain ⟨s,j,he,hst⟩ := native_qualified_by (S.search 0) htime i hq
  have ha := (S.search 0).attained s j he
  refine ⟨s,⟨by simpa [S.initial_release] using ha.1,hst⟩,j,?_⟩
  rw [E.support_record_eq 10 true 0 ω]
  rw [show ((10 : ℝ≥0) : ℝ) = 10 by norm_num,he]
  rfl

/-- The consequence-mode action channel qualifies at its initial release.
The record is a derived native act; its feedback then enters the same world. -/
theorem initial_act (hD : (data σ g α W v false).Admissible) (ω : Ω) :
    (experiment hD G hG u hu).supportRecord 10 false 0 ω = (0, Sum.inl 0) := by
  let E := experiment hD G hG u hu
  let S := (E.supportHistory ω).native 10 false
  have hout (z : NativeReadState 2 Unit) : (mind hD).reads.output z = 0 := by
    norm_num [mind,RationalMind.toInstance,data,RationalMind.readMap,linearRead_apply]
  have he : (S.search 0).event = some (0,0) := by
    apply (native_event_iff (S.search 0) 0).mpr
    refine ⟨by rw [S.initial_release],by norm_num,?_,?_,?_,?_⟩
    · change 0 ≤ (if (mind hD).reads.outputs 0 then
        (mind hD).reads.output (physicalReadState 0 ((E.supportHistory ω).realPath 0)) -
          (mind hD).reads.actionBar else -1)
      rw [hout]
      norm_num [mind,RationalMind.toInstance,data]
    · intro s hs hs0 j
      rw [S.initial_release] at hs
      linarith
    · intro j _
      change (mind hD).reads.output (physicalReadState j ((E.supportHistory ω).realPath 0)) ≤
        (mind hD).reads.output (physicalReadState 0 ((E.supportHistory ω).realPath 0))
      rw [hout,hout]
    · intro j _ _
      exact Fin.zero_le j
  rw [E.support_record_eq 10 false 0 ω]
  rw [show ((10 : ℝ≥0) : ℝ) = 10 by norm_num,he]
  rfl

include hu in
/-- Every presented positive input delivers strictly positive primary reward
in both value elements, uniformly over all allowed chronological histories. -/
theorem primary_positive (z : Fin 4 → ℝ) (hz : ∀ i, (u i : ℝ) ≤ z i)
    (j : Fin 4) (hj : 0 < u j) (b : Fin 2) :
    0 < (mind hD).drift.reward z b := by
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ (by exact_mod_cast hu i : (0 : ℝ) ≤ u i).trans (hz i)
  have hzj : 0 < z j := (by exact_mod_cast hj : (0 : ℝ) < u j).trans_le (hz j)
  dsimp [mind,RationalMind.toInstance,EquationInstance.drift]
  change 0 < ∑ i : {i // i ∈ (Finset.univ : Finset (Fin 4))}, ((1 / 100 : ℚ) : ℝ) * z i.val
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (by norm_num) (hz0 i)
  · exact ⟨⟨j,Finset.mem_univ j⟩,Finset.mem_univ _,mul_pos (by norm_num) hzj⟩

/-- A supplied first slot is exactly what the strict-past read distinguishes.
At the act time there is no response; at every later time the return increases
strictly. The input protocol and mind are unchanged. -/
theorem feedback_strict (h : FiniteActionHistory (Fin 4)) (j : Fin 4) (s t : ℝ)
    (hh : h.val 0 = (s, Sum.inl j)) (hst : s < t) (i : Fin 4) :
    returned u (actionPast s h) i = (u i : ℝ) ∧
    returned u (actionPast t h) i = (u i : ℝ) + slow ∧
    returned u (actionPast s h) i < returned u (actionPast t h) i := by
  simp [returned,actionPast,hh,hst,emptyActionSlot,slow]

/-- An explicit finite act history changes the world return.
At the act time the strict-past return agrees with the empty history; one
unit later it is strictly greater. This has no history-law premise. -/
theorem feedback_example (j i : Fin 4) :
    returned u (actionPast 0 (recordAction (emptyHistory (Fin 4)) 0 0 j)) i =
      returned u (emptyHistory (Fin 4)) i ∧
    returned u (emptyHistory (Fin 4)) i <
      returned u (actionPast 1 (recordAction (emptyHistory (Fin 4)) 0 0 j)) i := by
  simp [returned,actionPast,recordAction,emptyHistory,emptyActionSlot,slow]

end
end MindFormal.ReadWitness

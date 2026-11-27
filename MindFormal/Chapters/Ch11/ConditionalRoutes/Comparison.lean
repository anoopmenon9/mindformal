import MindFormal.Chapters.Ch11.ConditionalRoutes.Certification
import MindFormal.Run.ConditionalRoutes.FirstAnswer

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! Actual native preparation mixtures, with four separate binary bills. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory PageFamily Page
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B)

/-- `forward=true` selects the acquired affirmative answer route. -/
def probability (forward task : Bool) : ℝ :=
  answerProbability (experimentWorld parameters B hB horizon (world B (!forward) task))
    horizon answerStart deadline endorse

theorem response_errors (forward task : Bool) :
    |probability B hB forward task-referenceAnswer forward task| ≤ 1/100 := by
  have h := binary_error B hB (!forward) task
  cases forward <;> cases task <;> simpa [probability,referenceAnswer] using h

theorem population_comparison :
    (∀ θ ∈ Icc (0 : ℝ) 1,
      |populationGap θ (probability B hB)-(2*θ-1)| ≤ 1/50) ∧
    0 < populationGap (3/4) (probability B hB) ∧
      populationGap (1/4) (probability B hB) < 0 := by
  have he := response_errors B hB
  constructor
  · intro θ hθ
    have h := population_gap_error hθ.1 hθ.2 (probability B hB) (fun _ _ ↦ 1/100) he
    have hp : pairedPrice θ (fun _ _ ↦ (1/100 : ℝ)) = 1/50 := by
      unfold pairedPrice preparationMean
      ring
    simpa only [hp] using h
  · exact opposite_population_signs (probability B hB) (fun _ _ ↦ 1/100) he
      (by norm_num [pairedPrice,preparationMean]) (by norm_num [pairedPrice,preparationMean])

theorem query_rival (negative task : Bool) (ω : Ω)
    (h : PathCertificate B hB negative task ω) {t : ℝ} (ht : t ∈ Icc (ready : ℝ) deadline)
    (i : Content) (hne : i ≠ endorse) :
    ((experimentWorld parameters B hB horizon (world B negative task)).supportHistory ω).reads.guards false
      (((experimentWorld parameters B hB horizon (world B negative task)).supportHistory ω).realPath t) i < 0 := by
  let G := (experimentWorld parameters B hB horizon (world B negative task)).supportHistory ω
  change (if parameters.outputs i then G.reads.output (physicalReadState i (G.realPath t))-parameters.action else -1) < 0
  by_cases hi : i = decline
  · subst i
    simp only [parameters,endorse,decline]
    exact sub_neg.mpr (h.scores t ht).1
  · have ho : parameters.outputs i = false := by simp [parameters,hne,hi]
    rw [ho]; norm_num

/-- This event asserts the first answer in the original native record, or
excludes every native act throughout the entire query deadline interval. -/
theorem native_patterns (negative task : Bool) : ∃ good : Set Ω, MeasurableSet good ∧
    1-1/100 ≤ B.μ.real good ∧ ∀ ω ∈ good,
      PathCertificate B hB negative task ω ∧
      (if negative = task then
        FirstWindowAnswer (experimentWorld parameters B hB horizon (world B negative task))
          horizon ready deadline endorse ω
      else ∀ k t i, t ∈ Icc (ready : ℝ) deadline →
        (experimentWorld parameters B hB horizon (world B negative task)).supportRecord horizon false k ω ≠ (t,Sum.inl i)) := by
  classical
  obtain ⟨good,hm,hp,hcert⟩ := certified_query B hB negative task
  refine ⟨good,hm,hp,fun ω hω ↦ ⟨hcert ω hω,?_⟩⟩
  let E := experimentWorld parameters B hB horizon (world B negative task)
  let G := E.supportHistory ω
  have hc := hcert ω hω
  have hlabel : ∀ k t i, t ∈ Icc (ready : ℝ) deadline → E.supportRecord horizon false k ω = (t,Sum.inl i) → i = endorse := by
    intro k t i ht he
    by_contra hne
    have hn := (E.support_record_event_iff horizon false k ω t i).mp he
    have hg := ((G.native horizon false).search k).attained t i hn |>.2.2
    exact (not_lt_of_ge hg) (query_rival B hB negative task ω hc ht i hne)
  by_cases he : negative = task
  · rw [ite_eq_left he]
    apply first_window_answer E horizon ready deadline endorse ω _ hlabel
    have hg t (ht : t ∈ Icc answerStart deadline) := native_guard B hB negative task ω hc ht
    have hw : ∀ t ∈ Icc answerStart deadline, 0 ≤ G.reads.guards false (G.realPath t) endorse := by
      intro t ht
      have hh := hg t ht
      rw [ite_eq_left he] at hh
      exact hh.1
    have hr : ∀ t ∈ Icc answerStart deadline, ∀ i, i ≠ endorse → G.reads.guards false (G.realPath t) i < 0 := by
      intro t ht i hi
      have hh := hg t ht
      rw [ite_eq_left he] at hh
      exact hh.2 i hi
    obtain ⟨k,t,ht,hn⟩ := native_answer_in_window (G.native horizon false)
      (by norm_num [answerStart,ready,queryLength])
      (show answerStart+G.pause false ≤ deadline by
        change answerStart+parameters.pause false ≤ deadline
        norm_num [answerStart,deadline,ready,queryLength,parameters])
      (by norm_num [deadline,ready,queryLength,horizon]) endorse hw hr
    refine ⟨k,t,⟨?_,ht.2⟩,(E.support_record_event_iff horizon false k ω t endorse).mpr hn⟩
    exact (show (ready : ℝ) ≤ answerStart by norm_num [answerStart,queryLength]).trans ht.1
  · rw [ite_eq_right he]
    intro k t i ht hrec
    have hi := hlabel k t i ht hrec
    subst i
    have hn := (E.support_record_event_iff horizon false k ω t endorse).mp hrec
    have hg := ((G.native horizon false).search k).attained t endorse hn |>.2.2
    have hl : G.reads.guards false (G.realPath t) endorse < 0 := by
      change (if parameters.outputs endorse then G.reads.output (physicalReadState endorse (G.realPath t))-parameters.action else -1) < 0
      simp only [parameters,endorse,decline]
      exact sub_neg.mpr ((hc.scores t ht).2.1 he)
    exact (not_lt_of_ge hg) hl

end
end MindFormal.ConditionalRoutes.Acquired

import MindFormal.Chapters.Ch11.ConditionalRoutes.Answers
import MindFormal.Example.ConditionalRoutes.AcquiredNoise
import MindFormal.Run.ConditionalRoutes.Binary

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! A measurable event is constructed from original innovations. Its mass
and every native guard are derived, rather than stipulated. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory PageFamily Page Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B) (negative task : Bool)

local notation "E" => experimentWorld parameters B hB horizon (world B negative task)

structure PathCertificate (ω : Ω) : Prop where
  acquired : AcquiredAt negative (((E).supportHistory ω).state ready)
  rows : ∀ t ∈ Icc (ready : ℝ) deadline, QueryAt negative (((E).supportHistory ω).state t)
  input : ∀ t ∈ Icc (0 : ℝ) horizon, ((E).supportHistory ω).input t =
    strictPastInput (world B negative task).world t
      (((((E).supportHistory ω).toFinite horizon).coupledHistory false).val) ω
  original_good : (E).own.data.toPhysicalNoiseData.Good ω
  original_driver : ∀ t ≤ horizon, ∀ c : Coord 11,
    ((E).supportHistory ω).driver t c = ∑ j, matrix parameters.s c j*B.brownian j t ω
  activity_noise : ∀ s ∈ Icc (0 : ℝ) horizon, ∀ i,
    |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ noiseLevel
  relation_noise : ∀ s ∈ Icc (0 : ℝ) horizon, ∀ i j,
    |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ noiseLevel
  gain_motion : actualGain ((E).supportHistory ω) 0 = parameters.m ∧
    ∃ t ∈ Ioc (0 : ℝ) (1/10), parameters.m < actualGain ((E).supportHistory ω) t
  scores : ∀ t ∈ Icc (ready : ℝ) deadline,
    ((E).supportHistory ω).reads.output
      (physicalReadState decline (((E).supportHistory ω).realPath t)) < parameters.action ∧
    (negative ≠ task → ((E).supportHistory ω).reads.output
      (physicalReadState endorse (((E).supportHistory ω).realPath t)) < parameters.action) ∧
    (negative = task → answerStart ≤ t → parameters.action < ((E).supportHistory ω).reads.output
      (physicalReadState endorse (((E).supportHistory ω).realPath t)))

theorem certified_query : ∃ good : Set Ω, MeasurableSet good ∧
    1-1/100 ≤ B.μ.real good ∧ ∀ ω ∈ good, PathCertificate B hB negative task ω := by
  let := B.probability
  conv in (1-(1/100 : ℝ)) => rw [← sub_zero (1-(1/100 : ℝ))]
  apply certified_event B.μ (bad B hB negative task) Set.univ _ (noise_price B hB negative task)
    (show B.μ.real (Set.univ : Set Ω)ᶜ ≤ 0 by simp)
  filter_upwards [acquisition_bounds B hB negative task, noise_driver B hB negative task,
    native_input B hB negative task, original_innovations B hB negative task,
    gain_moves B hB negative task] with ω ha hn hi ho hg hbad _
  have hx s hs i := hn hbad s hs (.inr i)
  have hw s hs i j := hn hbad s hs (.inl (i,j))
  have hRH : (ready : ℝ) ≤ horizon := by norm_num [ready,horizon]
  have hacq := ha (fun s hs ↦ hx s ⟨hs.1,hs.2.trans hRH⟩)
    (fun s hs ↦ hw s ⟨hs.1,hs.2.trans hRH⟩)
  have hc := query_continuation B hB negative task ω hi hx hw hacq.1 hacq.2
  exact ⟨hacq.2,hc.1,hi,ho.1,ho.2,hx,hw,hg,
    query_scores B hB negative task ω hi hx hc.1 hc.2.1 hc.2.2⟩

theorem native_guard (ω : Ω) (h : PathCertificate B hB negative task ω)
    {t : ℝ} (ht : t ∈ Icc answerStart deadline) :
    (if negative = task then
      0 ≤ ((E).supportHistory ω).reads.guards false (((E).supportHistory ω).realPath t) endorse ∧
      ∀ i, i ≠ endorse → ((E).supportHistory ω).reads.guards false
        (((E).supportHistory ω).realPath t) i < 0
    else ((E).supportHistory ω).reads.guards false (((E).supportHistory ω).realPath t) endorse < 0) := by
  have htR : t ∈ Icc (ready : ℝ) deadline := ⟨by
    have hh : (ready : ℝ) ≤ answerStart := by norm_num [answerStart,queryLength]
    exact hh.trans ht.1,ht.2⟩
  have hs := h.scores t htR
  by_cases he : negative = task
  · rw [ite_eq_left he]
    constructor
    · change 0 ≤ (if parameters.outputs endorse then _-parameters.action else -1)
      norm_num only [parameters,endorse,decline,decide_true,↓reduceIte]
      exact sub_nonneg.mpr (hs.2.2 he ht.1).le
    · intro i hne
      change (if parameters.outputs i then _-parameters.action else -1) < 0
      by_cases hi : i = decline
      · subst i
        simp only [parameters,endorse,decline]
        exact sub_neg.mpr hs.1
      · have ho : parameters.outputs i = false := by simp [parameters,hne,hi]
        rw [ho]; norm_num
  · rw [ite_eq_right he]
    change (if parameters.outputs endorse then _-parameters.action else -1) < 0
    norm_num only [parameters,endorse,decline,decide_true,↓reduceIte]
    exact sub_neg.mpr (hs.2.1 he)

theorem binary_error :
    |answerProbability (E) horizon answerStart deadline endorse-
      (if negative = task then 1 else 0)| ≤ 1/100 := by
  obtain ⟨good,hm,hp,hgood⟩ := certified_query B hB negative task
  have h := native_binary_error (E) horizon answerStart deadline endorse (decide (negative = task))
    good hm (1/100) hp (by norm_num [answerStart,ready,queryLength])
    (by norm_num [deadline,ready,queryLength,horizon])
    (fun ω _ ↦ by
      change answerStart+parameters.pause false ≤ deadline
      norm_num [answerStart,deadline,ready,queryLength,parameters])
    (by
      intro ω hω
      by_cases he : negative = task
      · simp only [he,decide_true,↓reduceIte]
        constructor
        · intro t ht
          have hg := native_guard B hB negative task ω (hgood ω hω) ht
          simp only [he,↓reduceIte] at hg
          exact hg.1
        · intro t ht i hi
          have hg := native_guard B hB negative task ω (hgood ω hω) ht
          simp only [he,↓reduceIte] at hg
          exact hg.2 i hi
      · simp only [he,decide_false]
        intro t ht
        simpa only [he,↓reduceIte] using native_guard B hB negative task ω (hgood ω hω) ht)
  simpa only [decide_eq_true_eq] using h

end
end MindFormal.ConditionalRoutes.Acquired

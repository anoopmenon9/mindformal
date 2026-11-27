import MindFormal.Example.A652Semantic.TeachingRun

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1000001
      (pairedGenerator.markLaw 1000001 (by norm_num) paired_rate_cap))

/-- Qualification constructs both first native events, with all competing
labels handled by the native search. The return is then identified on the
actual strict-past action history, inside the original training interval. -/
theorem native_teaching (A : BankChoice) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hebar : 2*ε < logicBar A/8) (w : Word) (ω : Ω)
    (hg : (wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).own.data.toPhysicalNoiseData.Good ω)
    (hactive : ∃ i,(1/32:ℝ) < mindActivity
      (((wordExperiment B hB clock A ε (logicBar A) hε hε1 (logicBar_pos A) w).supportHistory
        ω).state (teachingTime A.C.P.activity.ν)) i) :
    let E := wordExperiment B hB clock A ε (logicBar A) hε hε1 (logicBar_pos A) w
    let G := E.supportHistory ω
    ∃ tf ifocus ta iact,
      tf ∈ Icc (0:ℝ) (teachingTime A.C.P.activity.ν) ∧
      ((G.native (trialHorizon A.C) true).search 0).event=some (tf,ifocus) ∧
      ta ∈ Icc (0:ℝ) (teachingTime A.C.P.activity.ν) ∧
      ((G.native (trialHorizon A.C) false).search 0).event=some (ta,iact) ∧
      ta+1/48 < A.C.T ∧
      actReturn ε (ta+1/48,actionPast (ta+1/48)
        (((G.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
      G.input (ta+1/48) iact=
        wordInput B 1000001 _ clock A.C.D.U (episodeCap A.C) A.C.T 0 w ω (ta+1/48) iact+ε := by
  intro E G
  let t := teachingTime A.C.P.activity.ν
  have ht0 := (teachingTime_pos A.C.P.activity.ν_pos).le
  have htT : t ≤ A.C.T := by linarith [(teaching_time_small A).2]
  have htH : t ≤ trialHorizon A.C := htT.trans (by
    exact_mod_cast (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ A.C.J.Lq from zero_le)).trans
      (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ A.C.J.H from zero_le)))
  obtain ⟨i,hi⟩ := hactive
  have hscore := PageFamily.score_error hε (physicalReadState i (G.realPath t))
  change |PageFamily.score ε (physicalReadState i (G.realPath t))-
    mindActivity (G.state t) i| < 2*ε at hscore
  have hbar := logic_bar_small A
  have hf : 0 ≤ G.reads.guards true (G.realPath t) i := by
    change 0 ≤ min (mindActivity (G.state t) i-logicBar A)
      (PageFamily.score ε (physicalReadState i (G.realPath t))-logicBar A/2)
    have hl := (abs_lt.mp hscore).1
    exact le_min (by linarith) (by linarith)
  have ha : 0 ≤ G.reads.guards false (G.realPath t) i := by
    change 0 ≤ PageFamily.score ε (physicalReadState i (G.realPath t))-logicBar A/2
    have hl := (abs_lt.mp hscore).1
    linarith
  obtain ⟨tf,ifocus,hef,htf⟩ := native_qualified_by
    ((G.native (trialHorizon A.C) true).search 0)
    ⟨by rw [(G.native (trialHorizon A.C) true).initial_release]; exact ht0,htH⟩ i hf
  obtain ⟨ta,iact,hea,hta⟩ := native_qualified_by
    ((G.native (trialHorizon A.C) false).search 0)
    ⟨by rw [(G.native (trialHorizon A.C) false).initial_release]; exact ht0,htH⟩ i ha
  have htf0 : 0 ≤ tf := by
    have hh := ((G.native (trialHorizon A.C) true).search 0).attained tf ifocus hef
    simpa only [(G.native (trialHorizon A.C) true).initial_release] using hh.1
  have hta0 : 0 ≤ ta := by
    have hh := ((G.native (trialHorizon A.C) false).search 0).attained ta iact hea
    simpa only [(G.native (trialHorizon A.C) false).initial_release] using hh.1
  have hr0 : 0 ≤ ta+1/48 := by linarith
  have hrT : ta+1/48 < A.C.T := by linarith [(teaching_time_small A).2]
  have hmark : TaskPreparations.pulseMark (1/24) (ta+1/48)
      (actionPast (ta+1/48)
        (((G.toFinite (ta+1/48).toNNReal).coupledHistory false).val))=Sum.inl iact := by
    rw [TaskPreparations.physical_history_native]
    apply TaskPreparations.pulseMark_native _ 0 ta iact _ (1/24) (ta+1/48)
      (by change (1/24:ℝ) ≤ 1/8; norm_num)
      ⟨by linarith,by linarith⟩
    rw [Real.coe_toNNReal _ hr0]
    exact TaskPreparations.native_event_at_later_horizon G (trialHorizon A.C)
      (ta+1/48) ta false 0 iact hea (by linarith)
  have hreturn : actReturn ε (ta+1/48,actionPast (ta+1/48)
      (((G.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε := by
    simp only [actReturn,hmark,ite_true]
  refine ⟨tf,ifocus,ta,iact,⟨htf0,htf⟩,hef,⟨hta0,hta⟩,hea,hrT,hreturn,?_⟩
  rw [physicalGlobal_input_eq G (ta+1/48).toNNReal (ta+1/48)
    ⟨hr0,by simp⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left hr0]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    (liveWorld A.C.P ε (logicBar A) hε (logicBar_pos A) B (neutralWorld B clock A w)).world
      (ta+1/48) _ ω else 0) iact=_
  rw [ite_eq_left hg]
  change _+actReturn ε _ iact=_+ε
  rw [hreturn]
  rfl

end
end MindFormal.A652Semantic

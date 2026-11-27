import MindFormal.Example.A652Semantic.NativeTeaching
import MindFormal.Tools.A617Judgment.EpisodeBatteryProbability

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1000001
      (pairedGenerator.markLaw 1000001 (by norm_num) paired_rate_cap))

/-- A conclusion about the actual complete run. In particular the two
events and the input return refer to its own native strict-past history. -/
structure TrialCertificate (A : BankChoice) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (w : Word) (ω : Ω) : Prop where
  good : (wordExperiment B hB clock A ε (logicBar A) hε hε1
    (logicBar_pos A) w).own.data.toPhysicalNoiseData.Good ω
  raw : ∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),∀ i,
    |((wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤
        A.C.D.bx+A.C.J.bq
  core : ∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),
    ‖coreState (((wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω).state t)‖ ≤ 5
  logical : ∀ p : Port,logicBar A ≤ mindActivity
    (((wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω).state (trialHorizon A.C)) (portCode p) ↔
        entails {q | q ∈ w.list} p
  teaching : let G := (wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω
    ∃ tf ifocus ta iact,
      tf ∈ Icc (0:ℝ) (teachingTime A.C.P.activity.ν) ∧
      ((G.native (trialHorizon A.C) true).search 0).event=some (tf,ifocus) ∧
      ta ∈ Icc (0:ℝ) (teachingTime A.C.P.activity.ν) ∧
      ((G.native (trialHorizon A.C) false).search 0).event=some (ta,iact) ∧
      ta+1/48 < A.C.T ∧
      actReturn ε (ta+1/48,actionPast (ta+1/48)
        (((G.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
      G.input (ta+1/48) iact=
        wordInput B 1000001 _ clock A.C.D.U (episodeCap A.C) A.C.T 0 w ω (ta+1/48) iact+ε

/-- The certified actual act delivers positive primary input in both value
elements before training ends; positivity is derived from its strict-past
return, not supplied as an external response. -/
theorem TrialCertificate.primary {A : BankChoice} {ε : ℝ} {hε : 0 < ε} {hε1 : ε < 1}
    {w : Word} {ω : Ω} (h : TrialCertificate B hB clock A ε hε hε1 w ω) :
    let G := (wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω
    ∃ t : ℝ,0 ≤ t ∧ t < (A.C.T:ℝ) ∧ ∀ b,0 < delivery (G.input t) b := by
  obtain ⟨tf,ifocus,ta,iact,hf,hfe,ha,hae,ht,hr,hi⟩ := h.teaching
  let t := ta+1/48
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [ha.1]
  have hw := (word_input_bounds B clock A w ω t).1
  have hp : 0 < ((wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω).input t iact := by
    rw [hi]
    exact add_pos_of_nonneg_of_pos (hw iact) hε
  refine ⟨t,ht0,ht,?_⟩
  intro b
  change 0 < (if b=0 then (1:ℝ) else 2)*
    (∑ j,((wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω).input t j)
  apply mul_pos _ (hp.trans_le (Finset.single_le_sum
    (fun j _ ↦ (hw j).trans (live_input_bounds B hB clock A ε (logicBar A)
      hε hε1 (logicBar_pos A) w ω h.good ht0 j).1) (Finset.mem_univ iact)))
  change 0 < if b=0 then (1:ℝ) else 2
  split_ifs <;> norm_num

/-- One event pays the sum of all finite acquisition/read failures. No
independence between trials, acquisition and continued noise is used. -/
theorem battery_event (A : BankChoice) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (he2 : 2*ε < logicBar A/8) (he1 : comparisonError A ε < 1)
    (hebar : comparisonError A ε < logicBar A/8) :
    ∃ S : Set Ω,MeasurableSet S ∧ 1-85*A.C.price 1000001 ≤ B.μ.real S ∧
      (1/2:ℝ) < B.μ.real S ∧
      ∀ ω ∈ S,∀ w : Word,TrialCertificate B hB clock A ε hε hε1 w ω := by
  let := B.probability
  choose S hm hp ht using fun w : Word ↦ live_event B hB clock A ε hε hε1 he1 hebar w
  have hc := finite_intersection_probability B.μ S hm
    (fun _ ↦ A.C.price 1000001) hp
  have hsum : (∑ _ : Word,A.C.price 1000001)=85*A.C.price 1000001 := by
    simp only [Finset.sum_const,Finset.card_univ,word_count,nsmul_eq_mul,Nat.cast_ofNat]
  rw [hsum] at hc
  refine ⟨⋂ w,S w,hc.1,hc.2,by linarith [A.failure],?_⟩
  intro ω hω w
  obtain ⟨hg,hn,hs,hw,hnraw,hraw,hcore,hd,hl⟩ := ht w ω (mem_iInter.mp hω w)
  refine ⟨hg,hraw,hcore,hl,?_⟩
  exact native_teaching B hB clock A ε hε hε1 he2 w ω hg
    (teaching_qualification B hB clock A ε hε hε1 hebar w ω hn hs hw hnraw hd)

end
end MindFormal.A652Semantic

import MindFormal.Chapters.Ch20.OmissionTests.L84.ContinuedControl
import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureEvent

set_option linter.style.header false

/-! Native examination for the continued member of the actual paired
program. The common instruction and its two full-II compensating rows are
present in the reference; the control derives, rather than assumes, IV. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

theorem masked_output_margin (noise : ℝ) (s : PhysicalState 6 1 Unit Unit) (t : ℝ)
    (hclose : ‖s.val - maskedExamState t‖ ≤ 1 / 1000) (i : Fin 6)
    (hout : (exposureInstance hν hlam noise).reads.outputs i = true) :
    (exposureInstance hν hlam noise).reads.output (physicalReadState i s) <
      (exposureInstance hν hlam noise).reads.actionBar := by
  have hi : i ≠ (2 : Fin 6) := by
    intro he
    subst i
    norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance] at hout
  have hx := (norm_le_pi_norm (s.val-maskedExamState t) (.inr (.inl i))).trans hclose
  have hv := (norm_le_pi_norm (s.val-maskedExamState t)
    (.inr (.inr (.inl (i,0,()))))).trans hclose
  change |mindActivity s.val i-(if i = 2 then exposureLevel else 0)| ≤ 1/1000 at hx
  simp only [hi,ite_false,sub_zero] at hx
  change |mindValue s.val i 0 ()-0| ≤ 1/1000 at hv
  have ho : (exposureInstance hν hlam noise).reads.output (physicalReadState i s) =
      mindActivity s.val i+(1/1000000)*mindValue s.val i 0 () := by
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      RationalMind.readMap,linearRead_apply,physicalReadState]
  rw [ho]
  change _ < (↑(1/10 : ℚ) : ℝ)
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  linarith [(abs_le.mp hx).2,(abs_le.mp hv).2]

/-- One positive-probability event controls the original full state,
its actual held pulse and all output exclusions through the shared cut. -/
theorem continued_native_event (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    let A := pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) true
    let S := A.data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ (49/51 : ℝ) ≤ G.μ.real good ∧
      (∀ ω ∈ good, S.Good ω) ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0 : ℝ) 3,
          ‖(S.globalData ω).state t-maskedExamState t‖ ≤ 1/1000 ∧
          (S.globalData ω).pulse t = heldMode (some 2) ∧
          (∀ i, A.mind.reads.outputs i = true →
            A.mind.reads.output (physicalReadState i ((S.globalData ω).realPath t)) <
              A.mind.reads.actionBar)) ∧
        (S.globalData ω).W 3 0 2 < 2001 ∧
        3999 < (S.globalData ω).W 3 1 3 ∧
        (S.globalData ω).W 3 1 3 < 4001 := by
  intro A S
  have : IsProbabilityMeasure S.μ := G.probability
  obtain ⟨good,hgm,hgs,hm,hp⟩ := physical_learning_held_event S
    (fun _ ↦ continuedReference hν hlam 1) (continuedControl hν hlam G hG)
  have hb (ω : Ω) (hω : ω ∈ good) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 3) :
      ‖(S.globalData ω).state t-maskedExamState t‖ ≤ 1/1000 := by
    have htH : t ∈ Icc 0 ((3 : ℝ≥0) : ℝ) := by simpa using ht
    have h := (hp ω hω t ht).1
    have he := continued_control_error hν hlam G hG
    change ‖(S.globalData ω).state t-
      (continuedReference hν hlam 1).path.IccExtend (3 : ℝ≥0).coe_nonneg t‖ ≤ _ at h
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ htH,continued_reference_path] at h
    exact h.trans he
  refine ⟨good,hgm,?_,hgs,?_⟩
  · change 1-(continuedControl hν hlam G hG).failure ≤ G.μ.real good at hm
    linarith [continued_control_failure hν hlam G hG]
  · intro ω hω
    have hcb := (norm_le_pi_norm ((S.globalData ω).state 3-maskedExamState 3)
      (.inl (0,2))).trans (hb ω hω 3 (by norm_num))
    have hab := (norm_le_pi_norm ((S.globalData ω).state 3-maskedExamState 3)
      (.inl (1,3))).trans (hb ω hω 3 (by norm_num))
    change |(S.globalData ω).W 3 0 2-examLink 3| ≤ 1/1000 at hcb
    change |(S.globalData ω).W 3 1 3-4000| ≤ 1/1000 at hab
    refine ⟨fun t ht ↦ ⟨hb ω hω t ht,(hp ω hω t ht).2,
      fun i hi ↦ masked_output_margin hν hlam _ _ t (hb ω hω t ht) i hi⟩,?_,?_,?_⟩
    · linarith [(abs_le.mp hcb).2,exam_link_three]
    · linarith [(abs_le.mp hab).1]
    · linarith [(abs_le.mp hab).2]

end
end MindFormal.OmissionTests.L84

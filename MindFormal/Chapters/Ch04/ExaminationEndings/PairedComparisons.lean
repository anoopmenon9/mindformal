import MindFormal.Chapters.Ch04.ExaminationEndings.NativeEndings
import MindFormal.Example.ExaminationEndings.ActualGain
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The particular same-start pair, including its exact actual delivery
summary, first IV records, last native pulse expiries and positive joint
event. No exact actual gain-dose equality is asserted. -/
namespace MindFormal.ExaminationEndings.EndingCandidate
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem initial_focus_record (P : EquationGround Ω Unit) (hP : CompletedEquationGround P)
    (early : Bool) (ω : Ω) :
    (experiment P hP early).supportRecord 3 true 0 ω = (0,Sum.inl 0) := by
  let G := (experiment P hP early).supportHistory ω
  have hpause := pause_one P hP early ω
  have hprefix := prefix_of_release_margins (G.native 3 true) 0 1
    (by rw [hpause]; norm_num)
    (fun k hk ↦ by
      have hk0 : k=0 := by omega
      subst k
      simp only [Nat.cast_zero,zero_mul]
      exact ⟨initial_guard P hP early ω,
        fun j hj ↦ False.elim (hj (Subsingleton.elim _ _))⟩)
  apply (StateExperiment.support_record_event_iff _ 3 true 0 ω 0 0).mpr
  simpa using hprefix 0 (by norm_num)

/-- All noise, input and native-event obligations are derived for the
two protocols. P: any completed primitive ground. E/U: none. The error
price covers all four required scalar coordinates of both runs, with
arbitrary correlations on this ground. -/
theorem smooth_pair (P : EquationGround Ω Unit) (hP : CompletedEquationGround P) :
    let E₁ := experiment P hP true
    let E₂ := experiment P hP false
    E₁.mind = E₂.mind ∧ E₁.ground = E₂.ground ∧
      (∀ ω, E₁.start.state ω = E₂.start.state ω) ∧
    ∃ B : Set Ω, MeasurableSet B ∧ 0 < P.μ.real B ∧
      1-16*Real.exp (-(5000/3:ℝ)) ≤ P.μ.real B ∧
      ∀ ω ∈ B,
        E₁.supportRecord 3 true 0 ω = (0,Sum.inl 0) ∧
        E₂.supportRecord 3 true 0 ω = (0,Sum.inl 0) ∧
        LastPulseExpiry (E₁.supportHistory ω) 3 0 2 ∧
        LastPulseExpiry (E₂.supportHistory ω) 3 0 1 ∧
        (∀ b, (∫ t in (0:ℝ)..3,
          (E₁.supportHistory ω).data.reward ((E₁.supportHistory ω).input t) b) =
          ∫ t in (0:ℝ)..3,
          (E₂.supportHistory ω).data.reward ((E₂.supportHistory ω).input t) b) ∧
        ∀ early : Bool,
          (∀ t ∈ Icc (0:ℝ) 3, ∀ b,
            ((experiment P hP early).supportHistory ω).data.reward
              (((experiment P hP early).supportHistory ω).input t) b ∈
                Icc (1/10:ℝ) (1/2+small)) ∧
          ∃ t ∈ Icc (0:ℝ) 3,
            ((experiment P hP early).supportHistory ω).gain t ≠
              ((experiment P hP early).supportHistory ω).gain 0 := by
  dsimp only
  refine ⟨rfl,rfl,fun _ ↦ rfl,?_⟩
  obtain ⟨B,hBm,hBp,hprice,hB⟩ := joint_event P hP
  refine ⟨B,hBm,hBp,hprice,?_⟩
  intro ω hω
  refine ⟨initial_focus_record P hP true ω,initial_focus_record P hP false ω,
    ?_,?_,?_,?_⟩
  · simpa using actual_expiries P hP true ω (hB ω hω true).1 (hB ω hω true).2
  · simpa using actual_expiries P hP false ω (hB ω hω false).1 (hB ω hω false).2
  · exact ending_actual_equal_delivery rate_pos rate_pos small_pos small_pos noise_pos
      P hP ω (hB ω hω true).1 (hB ω hω false).1
  · intro early
    refine ⟨?_,actual_gain_nonconstant P hP early ω (hB ω hω early).1⟩
    intro t ht b
    change mind.drift.reward (((experiment P hP early).supportHistory ω).input t) b ∈
      Icc (1/10:ℝ) (1/2+small)
    rw [reward]
    exact (box P hP early).input_mem (hB ω hω early).1 (mem_univ ω) ht

end
end MindFormal.ExaminationEndings.EndingCandidate

import MindFormal.Example.Overlap.TestCalendar
import MindFormal.Example.Overlap.NoisyProfiles
import MindFormal.Example.Overlap.Equilibria
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! One measurable event connects blank-start acquisition, continued live
writers and the constructed 202-unit reference ODE for the actual test
calendar. Source endpoint classification and amplitude randomization remain
separate obligations; this file asserts no holding probabilities. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def testRun (d i : Fin 4) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :=
  run (completeProgram mainBank (testTail d (testAmplitude i)))
    (complete_program_nonnegative mainBank _ (test_tail_nonnegative d (amplitude_bounds i))) G hG ω

def testReference (d i : Fin 4) : ActivityReference mainBank (testInput d (testAmplitude i)) :=
  heldReference mainBank _ (test_input_measurable d (testAmplitude i))

structure TestRealization (d i : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  original : OriginalOwnRun (completeProgram mainBank (testTail d (testAmplitude i)))
    (complete_program_nonnegative mainBank _ (test_tail_nonnegative d (amplitude_bounds i))) G hG ω
  taught : Taught mainBank (testRun d i G hG ω)
  driver : DriverBound (testRun d i G hG ω) Htot
  input : ∀ t : HorizonTime H,
    (testRun d i G hG ω).input (trainEnd mainBank+t) = testInput d (testAmplitude i) t
  writer : ∀ t ∈ Icc (trainEnd mainBank) (trainEnd mainBank+H), ∀ l,
    |mindRelation ((testRun d i G hG ω).state t) (receiver l) (sender l)-mainBank.weight l| < gamma
  activity : ∀ t : HorizonTime H,
    ‖mindActivity ((testRun d i G hG ω).state (trainEnd mainBank+t))-(testReference d i).path t‖ < epsX
  cosine : ∀ k : Fin 3,
    |profileCosine (outgoing (mindRelation ((testRun d i G hG ω).state (trainEnd mainBank))) 0)
      (outgoing (mindRelation ((testRun d i G hG ω).state (trainEnd mainBank))) (concurrent k))-
        (k.val : ℝ)/2| < 12*gamma

/-- No taught bank or reference margin is assumed. The only stochastic
premise is the admitted completed 360-source Brownian ground. -/
theorem test_event (d i : Fin 4) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-zeta/2 ≤ G.μ.real good ∧
      ∀ ω ∈ good, TestRealization d i G hG ω := by
  obtain ⟨good,hm,hp,hgood⟩ := teaching_event mainBank (testTail d (testAmplitude i))
    (test_tail_nonnegative d (amplitude_bounds i)) G hG
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  obtain ⟨ho,ht,hξ,hg⟩ := hgood ω hω
  let X := testRun d i G hG ω
  have hd : X.data = (mind noise).drift := rfl
  have hT : trainEnd mainBank+H ≤ Htot := by
    have hh := (training_duration_bounds mainBank).2
    dsimp [Htot]
    linarith
  have hin (t : HorizonTime H) : X.input (trainEnd mainBank+t) = testInput d (testAmplitude i) t :=
    run_test_input mainBank d (amplitude_bounds i) G hG ω hg t
  have hunit (t : ℝ) (ht' : t ∈ Ioo (trainEnd mainBank) (trainEnd mainBank+H)) (j : Fin 18) :
      X.input t j ∈ Icc (0 : ℝ) 1 := by
    let τ : HorizonTime H := ⟨t-trainEnd mainBank,by constructor <;> linarith [ht'.1,ht'.2]⟩
    have he : trainEnd mainBank+(τ : ℝ) = t := by dsimp [τ]; ring
    rw [← he,hin τ]
    exact test_input_bounds d (amplitude_bounds i) τ j
  have hrows := test_rows_control X hd mainBank ht hξ hT hunit
  have hactivity := test_activity_control X hd mainBank ht hξ hT
    (testInput d (testAmplitude i)) (testReference d i) hunit hin
  exact ⟨ho,ht,hξ,hin,hrows,fun t ↦ (hactivity t).2,taught_cosine_error X ht⟩

end
end MindFormal.OverlapSource

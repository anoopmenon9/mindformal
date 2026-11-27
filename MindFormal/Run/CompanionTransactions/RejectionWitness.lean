import MindFormal.Run.CompanionSocial.HiddenMinds
import MindFormal.Equations.NativeCompletion
import MindFormal.Equations.CompanionTransactions.Coefficients

set_option linter.style.header false

namespace MindFormal.CompanionTransactions.RejectionWitness
noncomputable section
open Set MeasureTheory
open CompanionSocial.HiddenMinds
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two starts of the SAME admitted positive-loading mind. The full
native dynamics are subsequently solved; these arrays are not clamped. -/
def initial (high : Bool) : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => if high then 1 else 0
    | .inr (.inl _) => if high then 2 else 0
    | .inr (.inr (.inl _)) => if high then 2 else 1
    | .inr (.inr (.inr _)) => if high then 2 else 1,
    ⟨fun _ ↦ by cases high <;> norm_num [mindActivity],
      fun _ _ ↦ by cases high <;> norm_num [mindTrace]⟩⟩

def start (high : Bool) (G : EquationGround Ω Unit) : EquationStart G 1 2 Unit Unit :=
  ⟨fun _ ↦ initial high, measurable_const⟩

def data (high : Bool) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ConstantAmplitudeData Ω 1 2 Unit Unit Unit :=
  admittedConstantData (mind 0) (admission 0) (constant 0) G hG
    (world 0 G (PortProtocol.zero G)) (start high G)

def run (high : Bool) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω) : PhysicalGlobalData 1 2 Unit Unit :=
  (data high G hG).toPhysicalNoiseData.globalData ω

theorem complete (high : Bool) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) :
    (data high G hG).toPhysicalBrownianData.EvaluatedCompleteRun :=
  admitted_complete_run _ _ _ _ _ _ _

theorem path_zero (high : Bool) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (run high G hG ω).realPath 0 = initial high := by
  apply Subtype.ext
  exact physicalGlobal_state_zero _

/-- Same actual rejection on every horizon and every V slot; IV and
the noisy physical arrays still evolve. -/
theorem rejected (high : Bool) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ) (j : ℕ) :
    (((run high G hG ω).native H false).search j).event = none := by
  apply (native_none_iff _).mpr
  intro t ht i
  change output (physicalReadState i ((run high G hG ω).realPath t)) - 2 < 0
  exact sub_neg.mpr (output_below _)

theorem low_focus (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) (ω : Ω) :
    (((run false G hG ω).native 0 true).search 0).event = none := by
  apply (native_none_iff _).mpr
  intro t ht i
  have hr := ((run false G hG ω).native 0 true).initial_release
  have ht0 : t = 0 := by linarith [ht.1, ht.2]
  subst t
  change (mind 0).reads.guards true ((run false G hG ω).realPath 0) i < 0
  rw [path_zero]
  norm_num [PhysicalNativeReads.guards, mind, RationalMind.toInstance, rational, initial,
    physicalReadState, RationalMind.readMap, linearRead_apply, mindActivity, mindValue]

theorem high_focus (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) (ω : Ω) :
    (((run true G hG ω).native 0 true).search 0).event = some (0, 0) := by
  let S := (run true G hG ω).native 0 true
  have hr : S.release 0 = 0 := S.initial_release
  have he := (native_release_iff (S.search 0) (by rw [hr]) (0 : Fin 1)).mpr
    (show 0 ≤ (fun t ↦ (run true G hG ω).reads.guards true
        ((run true G hG ω).realPath t)) (S.release 0) 0 ∧ _ from by
      refine ⟨?_, ?_, ?_⟩
      · rw [hr]
        change 0 ≤ (mind 0).reads.guards true ((run true G hG ω).realPath 0) 0
        rw [path_zero]
        norm_num [PhysicalNativeReads.guards, mind, RationalMind.toInstance, rational, initial,
          physicalReadState, RationalMind.readMap, linearRead_apply, mindActivity, mindValue]
      · intro j _
        exact le_of_eq (congrArg _ (Subsingleton.elim j 0))
      · intro j _ _
        exact Fin.zero_le j)
  simpa only [hr] using he

/-- Initial physical state, trace and signed value differ despite identical
V rejection, and even the actual IV histories differ on horizon zero. -/
theorem retained_differ (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω) :
    mindActivity ((run false G hG ω).realPath 0).val 0 = 0 ∧
    mindActivity ((run true G hG ω).realPath 0).val 0 = 2 ∧
    mindTrace ((run false G hG ω).realPath 0).val 0 () = 1 ∧
    mindTrace ((run true G hG ω).realPath 0).val 0 () = 2 ∧
    mindValue ((run false G hG ω).realPath 0).val 0 0 () = 1 ∧
    mindValue ((run true G hG ω).realPath 0).val 0 0 () = 2 ∧
    (((run false G hG ω).native 0 true).search 0).event ≠
      (((run true G hG ω).native 0 true).search 0).event := by
  rw [path_zero, path_zero, low_focus, high_focus]
  norm_num [initial, mindActivity, mindTrace, mindValue]

/-- Actual zero-return start with nonzero full surprise; no annotation
can turn its trace-change/discount terms into zero. -/
theorem surprise_zero_time (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω) :
    (mind 0).drift.reward (fun _ ↦ 0) = 0 ∧
    assembledResidual (mind 0).drift (fun _ ↦ 0)
      ((run false G hG ω).realPath 0).val () 0 = -2 := by
  rw [path_zero]
  have hd (r : Unit → ℝ) (hr : 0 ≤ r) :
      (mind 0).drift.presenceDerivative r () = 1 := by
    simpa [mind, RationalMind.drift, RationalMind.toInstance, EquationInstance.drift, rational]
      using (rational 0).presenceDerivative_eq (admissible 0) r hr ()
  have hz := primary_zero (mind 0) (admission 0) (fun _ ↦ 0) (by simp)
  constructor
  · exact primary_zero _ (admission 0) _ (by simp)
  · simp only [assembledResidual, assembledPresenceRate]
    simp only [hd _ ((initial false).property.2 _)]
    norm_num [mind, RationalMind.toInstance, rational, EquationInstance.drift,
      initial, mindActivity, mindTrace, mindValue]
    exact congrFun hz 0

end
end MindFormal.CompanionTransactions.RejectionWitness

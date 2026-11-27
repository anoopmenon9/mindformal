import MindFormal.Example.A695LearningValue.FormationControl
import MindFormal.Example.A695LearningValue.FormationClearance

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def nativeMargin (D : PhysicalGlobalData 4 2 Unit Unit) (t : ℝ) (i : Fin 4) : ℝ :=
  assembledInputs D.data (D.input t) (D.pulse t) (D.state t) i -
    (11/100)*(1+∑ j, assembledInputs D.data (D.input t) (D.pulse t) (D.state t) j)

def nativeGain (D : PhysicalGlobalData 4 2 Unit Unit) (t : ℝ) : ℝ :=
  D.data.gain (fun a b ↦ |assembledResidual D.data (D.input t) (D.state t) a b|)

/-- Five original full-pool reads, with both singleton failures and both
return successes. The first battery is at the first recurrence. -/
def battery (D : PhysicalGlobalData 4 2 Unit Unit) (m : ℕ) : Prop :=
  0 < nativeMargin D (recurrence m) 2 ∧
  nativeMargin D (recurrence m+1) 2 < 0 ∧
  nativeMargin D (recurrence m+2) 2 < 0 ∧
  0 < nativeMargin D (recurrence m+3) 0 ∧
  0 < nativeMargin D (recurrence m+3) 1

/-- Formation by K occurrences, including every earlier declared battery. -/
def formedBy (D : PhysicalGlobalData 4 2 Unit Unit) (K : ℕ) : Prop :=
  ∃ m, m < K ∧ battery D m

def live (D : PhysicalGlobalData 4 2 Unit Unit) : Prop :=
  mindValue (D.state 0) 3 0 () < mindValue (D.state 1) 3 0 () ∧
  mindValue (D.state 0) 3 1 () < mindValue (D.state 1) 3 1 () ∧
  nativeGain D 0 < nativeGain D 1

def record (D : PhysicalGlobalData 4 2 Unit Unit) (H : ℝ≥0) : Prop :=
  ∀ c m, ((D.native H c).search m).event =
    if (m : ℝ)*D.pause c ≤ H then some ((m : ℝ)*D.pause c,3) else none

def horizon (K : ℕ) : ℝ≥0 := 8*(K : ℝ≥0)+8

variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_margin_eq (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ) (hu : (global G hG ω).input t = input t)
    (hq : (global G hG ω).pulse t = heldMode (some 3)) (i : Fin 4) :
    nativeMargin (global G hG ω) t i=margin (input t) ((global G hG ω).state t) i := by
  have hs : PhysicalMindState ((global G hG ω).state t) :=
    ((global G hG ω).realPath t).property
  unfold nativeMargin
  change assembledInputs drift _ _ _ i-(11/100)*(1+∑ j,assembledInputs drift _ _ _ j)=_
  rw [hu,hq]
  simp only [charge_original _ _ hs,margin]

theorem native_gain_eq (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ) (hu : (global G hG ω).input t = input t) :
    nativeGain (global G hG ω) t=gain (input t) ((global G hG ω).state t) := by
  have hs : PhysicalMindState ((global G hG ω).state t) :=
    ((global G hG ω).realPath t).property
  change drift.gain (fun a b ↦ |assembledResidual drift _ _ a b|)=_
  rw [hu]
  exact gain_original _ _ hs

theorem global_zero (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) : (global G hG ω).state 0=startState := physicalGlobal_state_zero _

theorem live_of_radius (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (hu : ∀ t, 0 ≤ t → (global G hG ω).input t = input t)
    (hl : ∀ a, 0 < liveTest a ((global G hG ω).state 1)) : live (global G hG ω) := by
  have hp := hl 0
  have hn := hl 1
  have hg := hl 2
  change 0 < mindValue ((global G hG ω).state 1) 3 0 ()-1/20 at hp
  change 0 < mindValue ((global G hG ω).state 1) 3 1 ()-1/10 at hn
  change 0 < gain (input 1) ((global G hG ω).state 1)-3/2 at hg
  have h0 : nativeGain (global G hG ω) 0=1 := by
    rw [native_gain_eq G hG ω 0 (hu 0 le_rfl),global_zero]
    simpa only [state_zero] using (reference_gain_moves true).1
  refine ⟨?_,?_,?_⟩
  · rw [global_zero]
    change (0 : ℝ)<_
    linarith
  · rw [global_zero]
    change (0 : ℝ)<_
    linarith
  · rw [h0,native_gain_eq G hG ω 1 (hu 1 (by norm_num))]
    linarith

theorem read_mem (K : ℕ) (a : Fin 5) : readTime a ∈ Icc 0 (horizon K : ℝ) := by
  have hk : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  fin_cases a <;> norm_num [readTime,horizon] <;> linarith

theorem one_mem (K : ℕ) : (1 : ℝ) ∈ Icc 0 (horizon K : ℝ) := by
  simp only [mem_Icc,horizon,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,
    NNReal.coe_ofNat]
  constructor
  · norm_num
  · have hk : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith

theorem recurrence_mem (K m : ℕ) (hm : m < K) :
    recurrence m ∈ Icc 0 (horizon K : ℝ) := by
  have hm' : (m : ℝ)<K := Nat.cast_lt.mpr hm
  have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  norm_num [recurrence,horizon]
  constructor <;> linarith

theorem same_record (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω ω' : Ω) (H : ℝ≥0) (hr : record (global G hG ω) H)
    (hr' : record (global G hG ω') H) :
    ∀ c m, (((global G hG ω).native H c).search m).event=
      (((global G hG ω').native H c).search m).event := by
  intro c m
  rw [hr c m,hr' c m]
  rfl

end
end MindFormal.A695LearningValue.Formation

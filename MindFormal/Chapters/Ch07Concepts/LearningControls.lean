import MindFormal.Equations.RationalMind
import MindFormal.Chapters.Ch07.CoupledRecall
set_option linter.style.header false
set_option linter.style.whitespace false

/-! BF2's complete-writer and complete-pool counter-states, built from finite
rational data. These are instantaneous controls, with no worked experiment. -/
namespace MindFormal.Concepts
noncomputable section
open Set
open scoped BigOperators

/-- The source's beta=1/2, identity-presence control, with state-dependent
surprise gain and both native read scores depending on activity and value.
All activity/relation/value noise rows are nonzero; trace noise is zero. -/
def learningControlData : RationalMind 2 1 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/10
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1
  gainCap := 10
  sensed := Finset.univ
  primary := {0}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 1
  outputActivity := 1
  outputValue := fun _ _ ↦ 1
  outputs := fun _ ↦ true
  awarenessBar := 1/2
  attentionBar := 1
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 0
  schedule := [⟨1,fun _ ↦ [0],fun _ ↦ 0⟩]

/-- Every finite admission field, including each nonzero C2 row, is checked. -/
theorem learningControlData_admissible : learningControlData.Admissible := by
  constructor <;> norm_num [learningControlData]

noncomputable def learningControl : EquationInstance 2 1 Unit Unit Unit :=
  learningControlData.toInstance learningControlData_admissible (1/1000)

theorem learningControl_admission : InstanceAdmission learningControl :=
  learningControlData.admission learningControlData_admissible (by norm_num)

/-- The displayed coactive state: receiver 0's only prediction is W_01=w;
V is its learned value, while both activities and presences equal one. -/
def coactiveState (w V : ℝ) : MindState (Fin 2) 1 Unit Unit := fun c ↦ match c with
  | .inl (i,j) => if i=0 ∧ j=1 then w else 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (i,_,_))) => if i=0 then V else 0
  | .inr (.inr (.inr _)) => 1

private theorem control_gain_eq (z : Unit → Fin 1 → ℝ) :
    learningControl.drift.gain z=1+min (z () 0) 10 := by
  norm_num [learningControl,learningControlData,RationalMind.toInstance,EquationInstance.drift]

private theorem control_drift (w V : ℝ) :
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState w V) (.inl (0,1)) =
      (1+min |V| 10)*(1/2-w) := by
  rw [relation_drift_eq]
  have hr : assembledResidual learningControl.drift (fun _ ↦ 0) (coactiveState w V) () 0 = -V := by
    rw [residual_of_settled_traces _ _ _ (by intro i l; rfl)]
    simp [learningControl, learningControlData, RationalMind.toInstance, EquationInstance.drift,
      coactiveState,
      mindTrace,mindValue]
  have hg : currentGain learningControl.drift (fun _ ↦ 0) (coactiveState w V) =
      1+min |V| 10 := by
    rw [currentGain,control_gain_eq,hr,abs_neg]
  have hs : structuralBracket learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState w V) 0 1=1/2-w := by
    norm_num [learningControl, learningControlData, RationalMind.toInstance,
      EquationInstance.drift, structuralBracket, coactiveState,
      mindTrace,mindRelation,mindActivity,Fin.sum_univ_two]
    ring
  rw [hg,hs]


/-- BF2.1's own pair: from the zero row its systematic write is positive;
with W=2 the same positive coactivity has the bracket -3/2. Raising actual
surprise from zero to one raises actual gain from one to two and doubles
the negative write. Values, gain, native scores and innovations remain live. -/
theorem coactivity_surprise_controls :
    InstanceAdmission learningControl ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 0 0) (.inl (0,1))=1/2 ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 2 0) (.inl (0,1))= -3/2 ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 2 1) (.inl (0,1))= -3 := by
  refine ⟨learningControl_admission,?_,?_,?_⟩ <;> rw [control_drift] <;> norm_num

/-- The complete-pool control printed in BF2.3: the return column grows
from one to two, while the remaining pool grows from one to four. -/
theorem feedback_pool_control :
    InstanceAdmission learningControl ∧
    normalizedTarget 1 (1/10) (![1,0] : Fin 2 → ℝ) 0=2/5 ∧
    normalizedTarget 1 (1/10) (![2,3] : Fin 2 → ℝ) 0=7/30 ∧
    (1:ℝ)/(1+1)=1/2 ∧ (2:ℝ)/(4+2)=1/3 ∧ (1/3:ℝ)<1/2 := by
  refine ⟨learningControl_admission,?_,?_,by norm_num,by norm_num,by norm_num⟩ <;>
    norm_num [normalizedTarget,pool,Fin.sum_univ_two]

/-- The instantaneous full-II root, with both contents coactive. It still
has negative activity drift, and with nonzero surprise also a value write;
thus a relation-writer balance alone is not a whole-state balance. -/
def balancedControlState (V : ℝ) : MindState (Fin 2) 1 Unit Unit := fun c ↦ match c with
  | .inl _ => 1/3
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (i,_,_))) => if i=0 then V else 0
  | .inr (.inr (.inr _)) => 1

theorem coactivity_not_balance (V : ℝ) :
    InstanceAdmission learningControl ∧
    (∀ i j,assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (balancedControlState V) (.inl (i,j))=0) ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (balancedControlState V) (.inr (.inl 0))= -57/70 := by
  refine ⟨learningControl_admission,?_,?_⟩
  · intro i j
    rw [relation_drift_eq]
    have h : structuralBracket learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
        (balancedControlState V) i j=0 := by
      norm_num [structuralBracket,learningControl,
      learningControlData,RationalMind.toInstance,
      EquationInstance.drift,
        balancedControlState,mindTrace,mindActivity,mindRelation,Fin.sum_univ_two]
    rw [h,mul_zero]
  · norm_num [assembledDrift,assembledInputs,assembledResidual,normalizedTarget,pool,
      learningControl,
      learningControlData,RationalMind.toInstance,
      EquationInstance.drift,balancedControlState,
      mindTrace,mindActivity,mindRelation,positivePartTransform,oneContentDriftData,rawInput,
      Fin.sum_univ_two]

/-- The numerical pool pair is realized by complete transformed inputs
of the admitted control, not unattached charge vectors. The return column
is 1 then 2, with all other transformed charge 0 then 3. -/
theorem native_feedback_pool_control :
    InstanceAdmission learningControl ∧
    assembledInputs learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 1 0)=(![1,0] : Fin 2 → ℝ) ∧
    assembledInputs learningControl.drift (![0,3]) (fun _ ↦ 0)
      (coactiveState 2 1)=(![2,3] : Fin 2 → ℝ) ∧
    normalizedTarget learningControl.activity.σ learningControl.activity.g
      (assembledInputs learningControl.drift (![0,3]) (fun _ ↦ 0) (coactiveState 2 1)) 0<
    normalizedTarget learningControl.activity.σ learningControl.activity.g
      (assembledInputs learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0) (coactiveState 1 0)) 0 := by
  have h0 : assembledInputs learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (coactiveState 1 0)=(![1,0] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [assembledInputs,rawInput,coactiveState,
      learningControl,learningControlData,RationalMind.toInstance,EquationInstance.drift,
      positivePartTransform,oneContentDriftData,mindRelation,mindActivity,Fin.sum_univ_two]
  have h1 : assembledInputs learningControl.drift (![0,3]) (fun _ ↦ 0)
      (coactiveState 2 1)=(![2,3] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [assembledInputs,rawInput,coactiveState,
      learningControl,learningControlData,RationalMind.toInstance,EquationInstance.drift,
      positivePartTransform,oneContentDriftData,mindRelation,mindActivity,Fin.sum_univ_two]
  refine ⟨learningControl_admission,h0,h1,?_⟩
  rw [h0,h1]
  norm_num [normalizedTarget,pool,learningControl,learningControlData,
    RationalMind.toInstance,Fin.sum_univ_two]

/-- At the full-II root the common surprise is nonzero and III still
writes. Neither coactivity nor greater surprise makes this a whole-mind
stationary state. -/
theorem surprise_not_balance :
    InstanceAdmission learningControl ∧
    (∀ i j,assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (balancedControlState 1) (.inl (i,j))=0) ∧
    assembledResidual learningControl.drift (fun _ ↦ 0) (balancedControlState 1) () 0= -1 ∧
    assembledDrift learningControl.drift (fun _ ↦ 0) (fun _ ↦ 0)
      (balancedControlState 1) (.inr (.inr (.inl (0,0,()))))= -1 := by
  refine ⟨learningControl_admission,(coactivity_not_balance 1).2.1,?_,?_⟩
  · rw [residual_of_settled_traces _ _ _ (by intro i l; rfl)]
    norm_num [learningControl,learningControlData,RationalMind.toInstance,EquationInstance.drift,
      balancedControlState,mindValue,mindTrace,Fin.sum_univ_two]
    simp [learningControl,RationalMind.toInstance,learningControlData]
  · norm_num [assembledDrift,assembledResidual,learningControl,learningControlData,
      RationalMind.toInstance,EquationInstance.drift,balancedControlState,mindValue,
      mindTrace,mindActivity,assembledPresenceRate,Fin.sum_univ_two]
    simp [learningControl,RationalMind.toInstance,learningControlData]


/-- Both printed counterexample preparations are physical states; signed
W and v remain unrestricted, and every activity and trace is positive. -/
theorem learning_control_states_physical (w V : ℝ) :
    PhysicalMindState (coactiveState w V) ∧ PhysicalMindState (balancedControlState V) := by
  constructor <;> constructor <;> intros <;>
    norm_num [PhysicalMindState,coactiveState,balancedControlState,mindActivity,mindTrace]

end
end MindFormal.Concepts

import MindFormal.Chapters.Ch10.L82.NGCheckingPair

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! A contrasting checking protocol returns different positive experience
in the two tasks. It reuses the same mind, start and positive-noise choice;
the only change is the predeclared received port of the check's return.
This constructs available information, not a learned semantic decoder. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

def selectedPort (answer : Bool) : Content := if answer then thought else negativeThought

/-- Exchange the old completion-return port with the declared answer
port. The two answer ports have no baseline presentation in the omission
stage; the distinction is received only after the native checking act. -/
def portMap (answer : Bool) (i : Content) : Content :=
  if i=selectedPort answer then donePort else if i=donePort then selectedPort answer else i

theorem portMap_involution (answer : Bool) (i : Content) :
    portMap answer (portMap answer i)=i := by
  fin_cases i <;> cases answer <;>
    norm_num [portMap,selectedPort,thought,negativeThought,donePort]

theorem portMap_answer (answer : Bool) :
    portMap answer thought=(if answer then donePort else thought) ∧
      portMap answer negativeThought=(if answer then negativeThought else donePort) := by
  cases answer <;> norm_num [portMap,selectedPort,thought,negativeThought,donePort]

def codedInput (answer : Bool) (ε duration t : ℝ)
    (h : FiniteActionHistory Content) (i : Content) : ℝ :=
  input ε 0 1 duration t h (portMap answer i)

theorem codedInput_bounds {ε : ℝ} (hε : 0≤ε) (answer : Bool)
    (duration t : ℝ) (h : FiniteActionHistory Content) (i : Content) :
    codedInput answer ε duration t h i ∈ Icc (0:ℝ) (1+ε) :=
  input_bounds hε 0 1 duration t h (portMap answer i)

theorem codedInput_norm {ε : ℝ} (hε : 0≤ε) (answer : Bool)
    (duration t : ℝ) (h : FiniteActionHistory Content) :
    ‖codedInput answer ε duration t h‖≤1+ε := by
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (codedInput_bounds hε answer duration t h i).1]
  exact (codedInput_bounds hε answer duration t h i).2

variable {Ω : Type*} [MeasurableSpace Ω]

def codedWorld (answer : Bool) (ε : ℝ) (hε : 0<ε) (σ : ℝ) (hσ : 0<σ)
    (G : EquationGround Ω Coord) (duration : ℝ) :
    ConstructedWorld (quietMind ε hε σ hσ) G where
  world := fun t h _ ↦ codedInput answer ε duration t h
  causal := {
    joint := Measurable.of_eval fun i ↦ (measurable_pi_apply (portMap answer i)).comp
      (world ε hε G 0 1 duration).causal.joint
    history_progressive := fun H ↦ by
      have hbase := (world ε hε G 0 1 duration).causal.history_progressive H
      let : MeasurableSpace Ω := G.filtration H
      exact Measurable.of_eval fun i ↦
        (measurable_pi_apply (portMap answer i)).comp hbase
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨1+ε,by linarith,fun t _ ↦ codedInput_norm hε.le answer duration t (actionPast t h)⟩ }
  nonnegative := fun _ _ _ _ _ i ↦ (codedInput_bounds hε.le answer _ _ _ i).1
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def informativeDuration : ℝ := 1/20

def informativeExperiment (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 6 2 Unit Unit Coord :=
  { acquiredExperiment ε hε informativeDuration G hG with
    world := codedWorld answer ε hε (constructionNoise ε hε informativeDuration)
      (constructionNoise_positive ε hε informativeDuration) G informativeDuration }

theorem informative_fixed_mind (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (informativeExperiment false ε hε G hG).mind=
      (informativeExperiment true ε hε G hG).mind ∧
    (informativeExperiment false ε hε G hG).start=
      (informativeExperiment true ε hε G hG).start ∧
    (informativeExperiment false ε hε G hG).ground=
      (informativeExperiment true ε hε G hG).ground := ⟨rfl,rfl,rfl⟩

theorem informative_initial_check (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (R : ℝ≥0)
    (ω : Ω) (c : Bool) :
    let E := informativeExperiment answer ε hε G hG
    (((E.supportHistory ω).native R c).search 0).event=some (0,checkPort) := by
  dsimp only
  exact initial_native_check ε hε _ rfl rfl R c

theorem informative_later_none (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (R : ℝ≥0)
    (hR : (R:ℝ)<1/5) (ω : Ω) (c : Bool) (k : ℕ) :
    let E := informativeExperiment answer ε hε G hG
    (((E.supportHistory ω).native R c).search (k+1)).event=none := by
  dsimp only
  exact short_native_none ε hε _ rfl rfl rfl R hR c k

/-- The input identity uses the actual strict-past record and its native
check. A future answer or a manually supplied checking event is not read. -/
theorem informative_input (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (R : ℝ≥0)
    (hR : (R:ℝ)<1/5) (ω : Ω)
    (hω : (informativeExperiment answer ε hε G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc 0 (R:ℝ)) :
    let E := informativeExperiment answer ε hε G hG
    (E.supportHistory ω).input t=
      codedInput answer ε informativeDuration t (actionPast t singleCheck) := by
  dsimp only
  rw [physicalGlobal_input_eq _ R t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1,short_history ε hε _ rfl rfl rfl R hR false]
  change (if (informativeExperiment answer ε hε G hG).own.data.toPhysicalNoiseData.Good ω
    then _ else 0)=_
  rw [ite_eq_left hω]
  rfl

end
end MindFormal.Logic.L82.NG1

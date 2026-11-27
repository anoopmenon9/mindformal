import MindFormal.Example.ValueWitnesses.NeutralMind
import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Run.PhysicalGlobalNative

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Native deterministic and own-noise constructions for the neutral
two-thought example. The focus mode is produced by IV, not prescribed. -/
namespace MindFormal.ValueWitnesses.NeutralFocus
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The complete deterministic reference, including its native focus,
pool, relations, values, D4 traces and (empty) action channel. -/
def nativeReference (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    PhysicalGlobalData 2 1 Unit Unit where
  data := (mind eps).drift
  regular := canonicalPresence_regular_of_primitives _ (regular eps)
    presence_derivative_regular
  rate_nonneg := fun _ ↦ by norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift]
  start := initial winner a
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun _ _ _ ↦ 100
  measurable := fun _ _ ↦ measurable_const
  nonnegative := fun _ _ _ _ _ ↦ by norm_num
  bounded := fun _ _ _ _ ↦ ⟨100,by norm_num,fun _ _ ↦ by
    change ‖(fun _ : Fin 2 ↦ (100 : ℝ))‖ ≤ 100
    simp⟩
  pause := fun _ ↦ 3
  pause_pos := fun _ ↦ by norm_num
  reads := (mind eps).reads

theorem nativeReference_initial (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    (nativeReference eps winner a).state 0 = (initial winner a).val :=
  physicalGlobal_state_zero _

theorem nativeReference_input (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) :
    (nativeReference eps winner a).input t = fun _ ↦ 100 := rfl

/-- Both branches have exactly the same complete input, not only a
summary of delivery. All differences are produced from the activity start. -/
theorem reference_pair_same_input (eps : ℝ) (a : ℝ≥0) :
    (nativeReference eps 0 a).input = (nativeReference eps 1 a).input := rfl

theorem reads_activity (eps : ℝ) (z : NativeReadState 1 Unit) :
    (mind eps).reads.attention z = z.val.1 := by
  simp [mind,data,RationalMind.toInstance,RationalMind.readMap,linearRead_apply]

theorem reads_output (eps : ℝ) (z : NativeReadState 1 Unit) :
    (mind eps).reads.output z = 0 := by
  simp [mind,data,RationalMind.toInstance,RationalMind.readMap,linearRead_apply]

theorem reference_initial_guard (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) :
    (nativeReference eps winner a).reads.guards true
      ((nativeReference eps winner a).realPath 0) i =
        if i = winner then (a : ℝ) else 0 := by
  have hi : (nativeReference eps winner a).realPath 0 = initial winner a := by
    apply Subtype.ext
    exact nativeReference_initial eps winner a
  rw [hi]
  simp [PhysicalNativeReads.guards,physicalReadState,
    nativeReference,mind,data,RationalMind.toInstance,RationalMind.readMap,linearRead_apply,
    initial,mindActivity]

theorem reference_initial_score (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) :
    (nativeReference eps winner a).reads.scores true
      ((nativeReference eps winner a).realPath 0) i =
        if i = winner then (a : ℝ) else 0 := by
  have hi : (nativeReference eps winner a).realPath 0 = initial winner a := by
    apply Subtype.ext
    exact nativeReference_initial eps winner a
  rw [hi]
  simp [PhysicalNativeReads.scores,physicalReadState,
    nativeReference,mind,data,RationalMind.toInstance,RationalMind.readMap,linearRead_apply,
    initial,mindActivity]

/-- Every strictly positive activity preparation has the strict desired
first IV winner at release zero, on every finite horizon including zero. -/
theorem reference_first_focus (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : 0 < a)
    (H : ℝ≥0) :
    (((nativeReference eps winner a).native H true).search 0).event =
      some (0,winner) := by
  let R := nativeReference eps winner a
  let S := R.native H true
  apply (native_event_iff (S.search 0) winner).mpr
  refine ⟨by rw [S.initial_release],H.coe_nonneg,?_,?_,?_,?_⟩
  · rw [reference_initial_guard,ite_eq_left rfl]
    exact a.coe_nonneg
  · intro s hs hslt
    rw [S.initial_release] at hs
    exact False.elim ((not_lt_of_ge hs) hslt)
  · intro j _
    rw [reference_initial_score,reference_initial_score,ite_eq_left rfl]
    split_ifs <;> simp_all
  · intro j _ he
    by_cases hj : j = winner
    · subst j
      exact le_rfl
    · rw [reference_initial_score,reference_initial_score,
        ite_eq_right hj,ite_eq_left rfl] at he
      exact False.elim ((ne_of_gt (show (0:ℝ) < a from ha)) he.symm)

/-- The exactly neutral preparation instead uses IV's declared index
tie rule. This proves its first record without a synthetic focus history. -/
theorem reference_neutral_focus (eps : ℝ) (H : ℝ≥0) :
    (((nativeReference eps 0 0).native H true).search 0).event = some (0,0) := by
  let S := (nativeReference eps 0 0).native H true
  apply (native_event_iff (S.search 0) 0).mpr
  refine ⟨by rw [S.initial_release],H.coe_nonneg,?_,?_,?_,?_⟩
  · simp [reference_initial_guard]
  · intro s hs hslt
    rw [S.initial_release] at hs
    exact False.elim ((not_lt_of_ge hs) hslt)
  · intro j _
    simp [reference_initial_score]
  · intro j _ _
    exact Fin.zero_le j

/-- The source output domain is empty; native action events are absent
for every deterministic reference, without an output clearance assumption. -/
theorem reference_no_action (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (H : ℝ≥0) :
    (((nativeReference eps winner a).native H false).search 0).event = none := by
  apply (native_none_iff _).mpr
  intro t _ i
  norm_num [nativeReference,PhysicalNativeReads.guards,mind,data,RationalMind.toInstance]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A common constant world; the causal, progressive, bounded and
off-sensed obligations are all proved at the complete-input level. -/
def world (eps : ℝ) (G : EquationGround Ω Coord) : ConstructedWorld (mind eps) G where
  world := fun _ _ _ _ ↦ 100
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨100,by norm_num,fun _ _ ↦ by simp [strictPastInput]⟩ }
  nonnegative := fun _ _ _ _ _ _ ↦ by norm_num [strictPastInput]
  off_sensed := by
    intro z h hh t ht i hi
    exact False.elim (hi (by simp [mind,data,RationalMind.toInstance]))

/-- An admitted positive-loading experiment for each branch of the
source preparation. No final bank, gap, record or probability is supplied. -/
def experiment (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 2 1 Unit Unit Coord where
  mind := mind eps
  admission := admitted heps
  constant := constant eps
  ground := G
  completed := hG
  world := world eps G
  start := ⟨fun _ ↦ initial winner a,measurable_const⟩

theorem experiment_pair_world (eps : ℝ) (heps : 0 < eps) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (experiment eps heps 0 a G hG).world.world =
      (experiment eps heps 1 a G hG).world.world := rfl

end
end MindFormal.ValueWitnesses.NeutralFocus

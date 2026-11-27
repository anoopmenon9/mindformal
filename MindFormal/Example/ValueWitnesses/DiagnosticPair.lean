import MindFormal.Example.LearningReferenceBuilder
import MindFormal.Example.ChoicePreparations.AwarenessNative

set_option linter.style.header false

/-! A constructed cost/reward reference pair. The output read is the same
opponent read in both preparations. Only the entering value bank changes.
Both physical starts have positive trace, so avoidance does not turn off III.
The diagnostic world is the strict-past world, not an assumed information bill. -/

namespace MindFormal.ValueWitnesses.DiagnosticPair
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

abbrev Coord := ChoicePreparations.Awareness.Coord
abbrev mind := ChoicePreparations.Awareness.mind 1

/-- Two histories differing in the entering appetitive/aversive bank. -/
def state (reward : Bool) : MindState (Fin 2) 2 Unit Unit :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1)
    (Sum.elim (fun iba ↦ if iba.1 = 0 ∧ iba.2.1 = (if reward then 0 else 1)
      then 2 else 0) (fun _ ↦ 1)))

theorem physical (reward : Bool) : PhysicalMindState (state reward) := by
  constructor <;> intros <;> norm_num [state, mindActivity, mindTrace]

def start (reward : Bool) : PhysicalState 2 2 Unit Unit :=
  ⟨state reward, physical reward⟩

/-- The passive stream contains the same primary rate in both cases. -/
def passive : C(ℝ, Fin 2 → ℝ) := ⟨fun _ i ↦ if i = 1 then 1 else 0, by fun_prop⟩

theorem passive_nonnegative (t : ℝ) : 0 ≤ passive t := by
  intro i
  change 0 ≤ if i = 1 then (1 : ℝ) else 0
  split_ifs <;> norm_num

/-- This is a complete I/II/III/D4 reference at prescribed mode zero,
produced by the primitive input solver. It is an auxiliary comparison;
DiagnosticReference constructs the reference compatible with native focus
and diagnostic feedback. No desired bank, curve or margin is an input. -/
def reference (reward : Bool) : LearningReference mind.drift 1 :=
  learningReferenceFromInput mind.drift
    (canonicalPresence_regular_of_primitives mind.drift
      (ChoicePreparations.Awareness.admitted (by norm_num : (0:ℝ) < 1)).regular
      (ChoicePreparations.Awareness.admitted
        (by norm_num : (0:ℝ) < 1)).presence_derivative_lipschitz)
    (fun l ↦ (ChoicePreparations.Awareness.admitted
      (by norm_num : (0:ℝ) < 1)).rate_positive l |>.le)
    1 passive (fun t _ ↦ passive_nonnegative t) (start reward)

theorem reference_fields (reward : Bool) :
    (reference reward).input = passive ∧ (reference reward).mode = 0 ∧
      (reference reward).path ⟨0, by norm_num, by norm_num⟩ = state reward := by
  exact ⟨rfl, rfl, learningReference_initial (reference reward)⟩

theorem entering_read (reward : Bool) :
    mind.reads.output (physicalReadState 0 (start reward)) =
      if reward then 2 else -2 := by
  rw [(ChoicePreparations.Awareness.reads 1 _).1]
  cases reward <;> norm_num [start, state, physicalReadState, mindValue]

theorem entering_guard (reward : Bool) :
    mind.reads.guards false (start reward) 0 = if reward then 1 else -3 := by
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
    ite_false]
  have ho : mind.reads.outputs 0 = true := by rfl
  have hb : mind.reads.actionBar = 1 := by norm_num [mind,
    ChoicePreparations.Awareness.mind, ChoicePreparations.Awareness.data,
    RationalMind.toInstance]
  rw [ho, ite_eq_left rfl, hb, entering_read]
  cases reward <;> norm_num

theorem delivery_passive (b : Fin 2) :
    mind.delivery (fun i ↦ if i.val = 1 then 1 else 0) b =
      if b = 0 then 1 else 1/2 := by
  classical
  have hp (i : {i // i ∈ mind.primary}) : i.val = 1 := by
    simpa [mind, ChoicePreparations.Awareness.mind,
      ChoicePreparations.Awareness.data, RationalMind.toInstance] using i.property
  have hc : Fintype.card {i // i ∈ mind.primary} = 1 := by decide
  change (∑ i : {i // i ∈ mind.primary},
    (↑(if b = 0 then (1:ℚ) else 1/2) : ℝ) * (if i.val = 1 then 1 else 0)) = _
  simp only [hp, ite_true, mul_one, Finset.sum_const, Finset.card_univ, hc,
    one_smul]
  fin_cases b <;> norm_num

/-- The full source correction is nonzero in both preparations, even
though the cost preparation is unqualified for action at its release. -/
theorem entering_write (reward : Bool) (i : Fin 2) (b : Fin 2) :
    assembledDrift mind.drift (passive 0) 0 (state reward)
      (.inr (.inr (.inl (i,b,())))) = -(1/2 : ℝ) := by
  cases reward <;> fin_cases i <;> fin_cases b <;>
    norm_num [mind, ChoicePreparations.Awareness.mind,
      ChoicePreparations.Awareness.data, RationalMind.toInstance,
      EquationInstance.drift, assembledDrift, assembledResidual,
      assembledPresenceRate, instance_reward_primary, state, passive,
      mindActivity, mindTrace, mindValue, Fin.sum_univ_succ]
    <;> norm_num [delivery_passive]

theorem reference_read_continuous (reward : Bool) :
    Continuous (fun t : ℝ ↦ mind.reads.output
      (physicalReadState 0 ((reference reward).realPath t))) := by
  simp only [(ChoicePreparations.Awareness.reads 1 _).1]
  change Continuous (fun t : ℝ ↦
    (reference reward).path.IccExtend (by norm_num) t
      (.inr (.inr (.inl (0,0,())))) -
    (reference reward).path.IccExtend (by norm_num) t
      (.inr (.inr (.inl (0,1,())))))
  fun_prop

theorem reference_entering_read (reward : Bool) :
    mind.reads.output (physicalReadState 0 ((reference reward).realPath 0)) =
      if reward then 2 else -2 := by
  have hi := (reference_fields reward).2.2
  have he : (reference reward).realPath 0 = start reward := by
    apply Subtype.ext
    exact (Set.IccExtend_val (NNReal.coe_nonneg (1:ℝ≥0)) (reference reward).path
      ⟨0, le_rfl, NNReal.coe_nonneg 1⟩).trans hi
  rw [he, entering_read]

/-- A genuine nonempty cost margin is obtained by continuity of the
constructed complete reference. The reward margin holds at the common
eligible release zero. This is a reference result, not a native-event claim. -/
theorem reference_margins : ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
    (∀ t ∈ Icc (0 : ℝ) h, mind.reads.output
      (physicalReadState 0 ((reference false).realPath t)) < -1) ∧
    1 + (1/2 : ℝ) < mind.reads.output
      (physicalReadState 0 ((reference true).realPath 0)) := by
  have hc := (reference_read_continuous false).continuousAt (x := 0)
  have hi := reference_entering_read false
  have hn : ∀ᶠ t : ℝ in 𝓝 0, mind.reads.output
      (physicalReadState 0 ((reference false).realPath t)) < -1 :=
    hc.eventually (Iio_mem_nhds (by dsimp only; rw [hi]; norm_num))
  obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min 1 (e/2), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_, ?_⟩
  · intro t ht
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  · rw [reference_entering_read]
    norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The causal diagnostic world is shared; its correction channel is
absent before an action and present after an action. -/
def experiment (reward : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : AdmittedExperiment Ω 2 2 Unit Unit Coord where
  mind := mind
  admission := ChoicePreparations.Awareness.admitted (by norm_num)
  constant := ChoicePreparations.Awareness.constant 1
  ground := G
  completed := hG
  world := ChoicePreparations.Awareness.world 1 G
  start := ⟨fun _ ↦ start reward, measurable_const⟩

theorem common_world (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (experiment false G hG).world.world = (experiment true G hG).world.world := rfl

theorem diagnostic_stream (h : FiniteActionHistory (Fin 2)) :
    (¬ ChoicePreparations.Awareness.acted h → ChoicePreparations.Awareness.input h 1 = 1) ∧
    (ChoicePreparations.Awareness.acted h → ChoicePreparations.Awareness.input h 1 = 2) :=
  (ChoicePreparations.Awareness.input_response h).2

end
end MindFormal.ValueWitnesses.DiagnosticPair

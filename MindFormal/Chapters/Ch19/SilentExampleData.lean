import MindFormal.Equations.RationalMind
import MindFormal.Equations.ProjectedWriter
import MindFormal.Run.SupportHistory
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.PhysicalPermutation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace MindFormal.SilentExample
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- Receiver 0 and exchangeable senders 1,2. Every nontrace loading is one
on the same source. Gain is 1+min(surprise,1); focus and output reads are zero
at zero bars, with only receiver 0 an output. -/
def data : RationalMind 3 1 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/4
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 0
  attentionValue := fun _ _ ↦ 0
  outputActivity := 0
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ i = 0
  awarenessBar := 0
  attentionBar := 0
  actionBar := 0
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inr (.inl _)) => 1
    | _ => 1/4
  schedule := []

/-- Every admission obligation is decided by the kernel. -/
theorem admissible : data.Admissible := by decide +kernel

def mind := data.toInstance admissible 1

theorem admission : InstanceAdmission mind := data.admission admissible one_pos

def constant : ConstantInstanceNoise mind :=
  ⟨fun c _ ↦ data.loading c (), fun _ ↦ by funext c j; simp [mind,RationalMind.toInstance]⟩

def exchange : Fin 3 ≃ Fin 3 := Equiv.swap 1 2

/-- Change only the receiver's two sender links. -/
def preparation (c : ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 then (if j = 1 then c else if j = 2 then -c else 0) else 0

def start (c : ℝ) : PhysicalState 3 1 Unit Unit :=
  ⟨ProjectedWriter.shift (fun k ↦ (data.start k : ℝ)) (preparation c), by
    constructor
    · intro i; norm_num [ProjectedWriter.shift,mindActivity,data]
    · intro i l; norm_num [ProjectedWriter.shift,mindTrace,data]⟩

/-- A receiver act changes the returned input at every port from one to
two. The existing world interface supplies its strict past. -/
def returnRead (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  fun _ ↦ if (h.val 0).2 = Sum.inl 0 then 2 else 1

theorem return_measurable : Measurable (returnRead : FiniteActionHistory (Fin 3) → Fin 3 → ℝ) := by
  apply Measurable.of_eval
  intro i
  have hs : Measurable (fun h : FiniteActionHistory (Fin 3) ↦ (h.val 0).2) :=
    ((measurable_pi_apply 0).comp measurable_subtype_coe).snd
  exact measurable_const.ite (hs (measurableSet_singleton (Sum.inl 0))) measurable_const

theorem return_bounds (h : FiniteActionHistory (Fin 3)) :
    0 ≤ returnRead h ∧ ‖returnRead h‖ ≤ 2 := by
  constructor
  · intro i; unfold returnRead; split_ifs <;> norm_num
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i; unfold returnRead; split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

def world (G : EquationGround Ω Unit) : ConstructedWorld mind G where
  world := fun _ h _ ↦ returnRead h
  causal := {
    joint := (return_measurable.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (return_measurable.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨2, by norm_num, fun t _ ↦ (return_bounds (actionPast t h)).2⟩ }
  nonnegative := fun _ h _ t _ ↦ (return_bounds (actionPast t h)).1
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Both preparations are actual own-noise experiments of the same admitted
mind and the same action-responsive world. Solver bounds do not freeze a path. -/
def experiment (c : ℝ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    StateExperiment Ω 3 1 Unit Unit Unit where
  mind := mind
  admission := admission
  ground := G
  completed := hG
  world := world G
  start := ⟨fun _ ↦ start c,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1
  radius := 2
  radius_pos := by norm_num
  inputBound := 2
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ 1
  bound_pos := fun _ ↦ one_pos
  amp_bound := by
    intro k z _ _ _
    rcases k with k | (k | (k | k)) <;>
      norm_num [mind,RationalMind.toInstance,data]

/-- The declared gain is nonconstant, and presence, drive focus and delivery
remain active. Every required loading row is nonzero and exchange invariant. -/
theorem mechanisms :
    mind.gain (fun _ _ ↦ 0) < mind.gain (fun _ _ ↦ 1) ∧
    mind.presence (fun _ ↦ 1) = 1 ∧
    mind.drive 0 1 0 = 1 ∧
    (∀ b, 0 < mind.delivery (fun _ ↦ 1) b) ∧
    ∀ k j, constant.matrix (ContentPermutation.coord exchange k) j = constant.matrix k j := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [mind,data,RationalMind.toInstance,Fin.sum_univ_succ]
  · norm_num [mind,data,RationalMind.toInstance]
  · norm_num [mind,data,RationalMind.toInstance]
  · intro b
    change 0 < ∑ i : {i : Fin 3 // i ∈ data.primary}, (data.delivery b i.val : ℝ) * 1
    norm_num [data,Finset.univ_eq_attach,Fin.sum_univ_succ]
  · intro k j
    rcases k with k | (k | (k | k)) <;> rfl

/-- Native guard values are independent of the physical state. All focus
scores tie at zero and receiver 0 has the first priority. -/
theorem guards (s : PhysicalState 3 1 Unit Unit) (c : Bool) (i : Fin 3) :
    mind.reads.guards c s i = if c then 0 else if i = 0 then 0 else -1 := by
  cases c
  · simp [PhysicalNativeReads.guards,mind,data,RationalMind.toInstance,
      RationalMind.readMap,linearRead_apply]
  · simp only [PhysicalNativeReads.guards,mind,data,RationalMind.toInstance,
      ContinuousMap.coe_mk,ite_true,RationalMind.readMap,linearRead_apply,
      Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,sub_zero]
    exact min_eq_right (s.property.1 i)

theorem scores (s : PhysicalState 3 1 Unit Unit) (c : Bool) (i : Fin 3) :
    mind.reads.scores c s i = 0 := by
  cases c <;> simp [PhysicalNativeReads.scores,mind,data,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply]

end
end MindFormal.SilentExample

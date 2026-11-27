import MindFormal.Example.A640SharedReports.NativeEnclosure
import MindFormal.Example.A640SharedReports.Preparation
import MindFormal.Example.A640SharedReports.ShortWriting
import MindFormal.Run.A640SharedReports.PairWorld
import MindFormal.Run.A640SharedReports.BoundedNative

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev deadline:ℝ≥0:=⟨100028/100000,by norm_num⟩
def perturbation:ℝ:=perturbationScale (1/100000000) 10000000000 10000000000 deadline
def budget:ℝ:=innovationScale (1/100000000) 10000000000 deadline
def amplitude:ℝ:=gaussianScale budget deadline 36 (1/256)

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ}

/-- The two parameter settings differ only in their pool floor; all
functions, value rates, native clocks and original innovation rows agree. -/
def group (floors:Fin 2→Bool) (P Q:Bool) {epsilon noise:ℝ}
    (he:0<epsilon) (hn:0<noise):
    PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit)
      (Fin 2×Sources) where
  member a:=mind a (floors a) false false epsilon noise
  admission a:=hsAdmissionOfConstant (admitted a (floors a) false false he hn)
    (constantNoise a (floors a) false false epsilon noise)
  start:=fun _ _ ↦ 0
  start_measurable:=fun _ ↦ stronglyMeasurable_const
  start_physical:=fun _ ↦ .of_forall fun _ ↦ zeroStart.property
  release:=fun _ _ _ ↦ 0
  release_measurable:=fun _ ↦ measurable_const
  pulseRemaining:=fun _ _ _ ↦ 0
  pulse_measurable:=fun _ ↦ measurable_const
  world:=A640SharedReports.Pair.world μ ℱ P Q

variable {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ}
  {he:0<epsilon} {hn:0<noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}

theorem actual_stream (t H:ℝ≥0) (ht:t ≤ H) (ω:Ω):
    r.rawInput t ω=A640SharedReports.Pair.stream P Q t
      (fun a ↦ actionPast t (r.records H ω a false).val):=by
  simpa only [group,A640SharedReports.Pair.world,PrimitiveWorld.read,id_eq] using
    r.rawInput_horizon ht ω

theorem input_bound (t:ℝ≥0) (ω:Ω) (a:Fin 2) (i:Fin 3):r.rawInput t ω a i ≤ 3:=by
  rw [actual_stream t t le_rfl ω]
  exact (A640SharedReports.Pair.stream_bounds P Q t _ a i).2

def complete [ℱ.IsRightContinuous] (L:r.Regulator):
    CompleteExperiment (A:=Fin 2) (N:=fun _ ↦ 3) (n:=fun _ ↦ 2)
      (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB:=
  BoundedNative.complete L 3 (fun _ _ ↦ by rfl) (by
    intro t ω a
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (r.rawInput_nonnegative t ω a i)]
    exact input_bound t ω a i)

variable [ℱ.IsRightContinuous]

def reference (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):LearningReference (comparisonData floor) deadline:=
  actualReference (complete L) (input_bound) floor deadline a ω

abbrev ref (L:r.Regulator) (a:Fin 2) (ω:Ω):LearningReference (comparisonData (floors a)) deadline:=
  reference L (floors a) a ω

theorem reference_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) (t:ℝ):
    (reference L floor a ω).input t=r.rawInput t.toNNReal ω a:=rfl

theorem training_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    (reference L floor a ω).input t=fun _ ↦ teachingInput:=by
  rw [reference_input,actual_stream t.toNNReal t.toNNReal le_rfl ω]
  funext i
  rw [Real.coe_toNNReal t ht.1.le]
  simp only [A640SharedReports.Pair.stream,ite_eq_left ht.2]

theorem blank_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {t:ℝ} (ht:t∈Ioo (1:ℝ) prepareEnd):
    (reference L floor a ω).input t=0:=by
  rw [reference_input,actual_stream t.toNNReal t.toNNReal le_rfl ω]
  funext i
  rw [Real.coe_toNNReal t (by linarith [ht.1])]
  have ht1:¬t<1:=by linarith [ht.1]
  have hte:t<A640SharedReports.Pair.entry:=ht.2
  simp only [A640SharedReports.Pair.stream,ht1,ite_false,hte,ite_true,Pi.zero_apply]

theorem ordinary (L:r.Regulator) (a:Fin 2):OrdinaryFloor (complete L) a:=by
  constructor
  · intro i;rfl
  · intro c hc
    change (if mindFloor c then some 0 else none)=none
    rw [hc];rfl
  · intro c;rfl

/-- The reference uses the actual input even on wrong-label histories.
One original-source corridor therefore precedes all event induction. -/
theorem enclosure (L:r.Regulator) (hemax:epsilon ≤ perturbation):
    ∀ᵐ ω ∂μ,ω∈primitiveGood B deadline noise budget →
      ∀ a (t:HorizonTime (deadline:ℝ)),
        ‖r.path a ⟨t,t.property.1⟩ ω-(ref L a ω).path t‖ ≤ 1/200000000:=by
  apply native_enclosure (complete L) (input_bound) deadline
    (by change (0:ℝ)<100028/100000;norm_num)
    (by change (100028/100000:ℝ) ≤ 2;norm_num) floors (fun _ ↦ false) (fun _ ↦ false)
    (fun _ ↦ epsilon) noise 10000000000 (by norm_num) (fun _ ↦ he.le)
    (fun _ ↦ hemax) (fun _ ↦ rfl) (ordinary L)
  filter_upwards [r.initial] with ω h a
  exact h a

end
end MindFormal.A640SharedReports.Source.Pair

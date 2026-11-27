import MindFormal.Example.A640SharedReports.PairBRead
import MindFormal.Run.A640SharedReports.Diagnostic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Diagnostic
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev deadline:=Pair.deadline
def readTime:ℝ:=prepareEnd+1/40000
def floors (a:Fin 2):Bool:=decide (a=1)

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]

def group {epsilon noise:ℝ} (he:0<epsilon) (hn:0<noise):
    PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit)
      (Fin 2×Sources):=
  {Pair.group floors false false he hn with world:=A640SharedReports.Diagnostic.world μ ℱ}

variable {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he hn) hB}

omit [ℱ.IsRightContinuous] in
theorem actual_input (t:ℝ≥0) (ω:Ω) (a:Fin 2):
    r.rawInput t ω a=A640SharedReports.Diagnostic.word t:=by
  simpa only [group,A640SharedReports.Diagnostic.world,PrimitiveWorld.read,id_eq] using
    congrFun (r.rawInput_horizon (H:=t) le_rfl ω) a

omit [ℱ.IsRightContinuous] in
theorem input_bound (t:ℝ≥0) (ω:Ω) (a:Fin 2) (i:Fin 3):r.rawInput t ω a i ≤ 3:=by
  rw [actual_input]
  exact (A640SharedReports.Diagnostic.word_bounds t i).2.trans (by norm_num)

def complete (L:r.Regulator):
    CompleteExperiment (A:=Fin 2) (N:=fun _ ↦ 3) (n:=fun _ ↦ 2)
      (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB:=
  BoundedNative.complete L 3 (fun _ _ ↦ rfl) (by
    intro t ω a
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (r.rawInput_nonnegative t ω a i)]
    exact input_bound t ω a i)

def reference (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):LearningReference (comparisonData floor) deadline:=
  actualReference (complete L) (input_bound (r:=r)) floor deadline a ω

theorem reference_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {s:ℝ} (hs:0 ≤ s):
    (reference L floor a ω).input s=A640SharedReports.Diagnostic.word s:=by
  change r.rawInput s.toNNReal ω a=_
  rw [actual_input,Real.coe_toNNReal _ hs]

theorem train_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {s:ℝ} (hs:s∈Ioo (0:ℝ) 1):
    (reference L floor a ω).input s=fun _ ↦ teachingInput:=by
  rw [reference_input L floor a ω hs.1.le]
  funext i
  simp only [A640SharedReports.Diagnostic.word,hs.2,ite_true]

theorem blank_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {s:ℝ} (hs:s∈Ioo (1:ℝ) prepareEnd):
    (reference L floor a ω).input s=0:=by
  rw [reference_input L floor a ω (by linarith [hs.1])]
  funext i
  have h1:¬s<1:=by linarith [hs.1]
  have hq:s<1+1/5000:=hs.2
  simp only [A640SharedReports.Diagnostic.word,h1,hq,ite_false,ite_true,Pi.zero_apply]

theorem query_input (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω) {s:ℝ} (hs:prepareEnd ≤ s):
    (reference L floor a ω).input s=queryWord true true:=by
  rw [reference_input L floor a ω (by
    have hp:0 ≤ prepareEnd:=by norm_num [prepareEnd]
    exact hp.trans hs)]
  have h1:¬s<1:=by dsimp [prepareEnd] at hs;linarith
  have hq:¬s<1+1/5000:=not_lt.mpr hs
  funext i
  simp only [A640SharedReports.Diagnostic.word,h1,hq,ite_false]
  fin_cases i <;> norm_num [queryWord]

theorem ordinary (L:r.Regulator) (a:Fin 2):OrdinaryFloor (complete L) a:=by
  constructor
  · intro i;rfl
  · intro c hc
    change (if mindFloor c then some 0 else none)=none
    rw [hc];rfl
  · intro c;rfl

theorem enclosure (L:r.Regulator) (hemax:epsilon ≤ Pair.perturbation):
    ∀ᵐ ω ∂μ,ω∈primitiveGood B deadline noise Pair.budget →
      ∀ a (t:HorizonTime (deadline:ℝ)),
        ‖r.path a ⟨t,t.property.1⟩ ω-(reference L (floors a) a ω).path t‖ ≤ 1/200000000:=by
  apply native_enclosure (complete L) (input_bound (r:=r)) deadline
    (by change (0:ℝ)<100028/100000;norm_num)
    (by change (100028/100000:ℝ) ≤ 2;norm_num) floors (fun _ ↦ false) (fun _ ↦ false)
    (fun _ ↦ epsilon) noise 10000000000 (by norm_num) (fun _ ↦ he.le)
    (fun _ ↦ hemax) (fun _ ↦ rfl) (ordinary L)
  filter_upwards [r.initial] with ω h a
  exact h a

/-- Acquired preparation, with both banks obtained from full II writing. -/
theorem preparation (L:r.Regulator) (floor:Bool) (a:Fin 2) (ω:Ω):
    (∀ i j,|refW (reference L floor a ω) prepareEnd i j| ≤ 11/1000000) ∧
    (∀ i,refX (reference L floor a ω) prepareEnd i<(1:ℝ)/10^12 ∧
      refR (reference L floor a ω) prepareEnd i<(1:ℝ)/10^12):=by
  have hH:prepareEnd ≤ (deadline:ℝ):=by
    change prepareEnd ≤ (100028/100000:ℝ);norm_num [prepareEnd]
  cases floor
  · have hh:=acquired_preparation (reference L false a ω) rfl hH
      (fun s hs ↦ train_input L false a ω hs) (fun s hs ↦ blank_input L false a ω hs)
    refine ⟨?_,hh.2⟩
    intro i j
    have ht:=abs_add_le (refW (reference L false a ω) prepareEnd i j-1/100000) (1/100000:ℝ)
    rw [sub_add_cancel] at ht
    norm_num at ht
    linarith [hh.1 i j]
  · have hh:=b_acquired_preparation (reference L true a ω) rfl hH
      (fun s hs ↦ train_input L true a ω hs) (fun s hs ↦ blank_input L true a ω hs)
    exact ⟨fun i j ↦ (hh.2.1 i j).trans (by norm_num),hh.2.2⟩

end
end MindFormal.A640SharedReports.Source.Diagnostic

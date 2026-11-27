import MindFormal.Example.A595Carried.ExactRecallCertificate
import MindFormal.Example.A595Carried.ExactRecallMechanisms
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory MindFormal.A595Carried.ExactRecall
open scoped NNReal Topology

/-- 12.29.1, exact RC9.8. P: the printed three-content, two-element mind,
its common causal input program and original eighteen-row Brownian ground;
the entering states differ only at the target's cue relation, 4 versus 0.
H: a completed ground only. All primitive coefficients, h=1e-5, awareness
3h/140, noise 5e-7 and allowance 1e-8 are fixed by the construction.
C: both actual native clocks fire strictly at zero on output 2 and exclude
all later events through h; their strict-past action causes the specified
two-channel return. The full reference is solved with both II terms, D4,
vector III, value-sensitive drive and reads and a moving surprise gain.
Its weak target face is invariant; its strong target stays above
3/70-228.2h and its endpoint activity exceeds h/25. The gain derivative is
-5/64 along that solved reference. The original full reflected-noise
comparison costs 36 exp(-20)<7.5e-8 with state error
2e-8 exp(.0082)<2.017e-8. The resulting measurable actual recall
probabilities are at least 1-7.5e-8 and at most 7.5e-8, and a constructed
event carries the complete path, drivers, inputs and both clock records.
No desired record, reference bound, recall event or favorable probability
is supplied. W/v are signed and unbounded; activity alone has its minimal
zero-floor push. No non-identification is asserted after the full entering
state and joint distribution are supplied. Steps: none. -/
@[clause "12.29" 1]
theorem result_12_29_1_exact_L598 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω ExactRecall.Coord) (hB : CompletedEquationGround B) :
    InstanceAdmission (ExactRecall.mind noise) ∧
    (experiment B hB true).mind=(experiment B hB false).mind ∧
    (initial true).val (.inl (1,0))=4 ∧ (initial false).val (.inl (1,0))=0 ∧
    (∀ c : ExactRecall.Coord,c≠.inl (1,0) → (initial true).val c=(initial false).val c) ∧
    (∀ d : Active.NoiseRows,
      loadNormSq ((constantNoise noise).matrix (Active.noiseRow d))=noise^2) ∧
    (∀ high : Bool,∀ t∈Icc (0:ℝ) horizon,
      (nativeReference high).state t=referencePath high t) ∧
    (∀ t∈Icc (0:ℝ) horizon,
      3/70-(1141/5)*(horizon:ℝ)≤ Active.targetAt 1 (referencePath true t)) ∧
    ((horizon:ℝ)/25 < mindActivity (referencePath true horizon) 1) ∧
    (∀ t∈Icc (0:ℝ) horizon,mindActivity (referencePath false t) 1=0) ∧
    (∀ high : Bool,HasDerivWithinAt (fun t ↦ Active.gainAt (referencePath high t))
      (-5/64) (Ici 0) 0) ∧
    stateError allowance<2017/100000000000 ∧ failure<(7.5e-8:ℝ) ∧
    (1-(7.5e-8:ℝ)≤ B.μ.real (recallEvent B hB true) ∧
      B.μ.real (recallEvent B hB false)≤ (7.5e-8:ℝ)) ∧
    (∀ high : Bool,∃ good : Set Ω,MeasurableSet good ∧
      1-failure≤ B.μ.real good ∧ ∀ z∈good,CertifiedPath B hB high z) := by
  obtain ⟨hw,hz,he⟩ := Recall.one_entering_relation
  exact ⟨admitted (by norm_num [noise]),rfl,hw,hz,he,
    Active.row_square noise,fun high _ ht ↦ native_reference_eq high ht,
    fun _ ht ↦ strong_target ht,strong_activity,fun _ ht ↦ weak_activity_zero ht,
    gain_derivative,error_numeric,failure_numeric,recall_probabilities B hB,
    recall_certificate B hB⟩

end
end MindFormal.A595Carried

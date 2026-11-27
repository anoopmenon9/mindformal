import MindFormal.Example.A695LearningValue.GateWitness
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.TargetGate
noncomputable section
open Set MeasureTheory A641Awareness.ZeroTargets
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 03.14.2, D1. On every actual reflected activity row the complete
transformed input is below its target gate exactly when the deterministic
target is zero. Over any nonnegative finite interval that gate gives the
decaying initial activity plus twice the supremum of the original driver
increments, with the physical regulator retained. The fluctuation cannot
be deleted: the internally constructed admitted constant-positive-loading
native mind starts at zero activity, has zero target at every time and
nevertheless has positive probability of crossing every positive finite
activity bar. Both II writers, unequal III rates, nonconstant gain, D4,
value-sensitive drive, native clocks and causal action returns remain
active. A strictly positive value-supported action at time zero while
unaware shows why the target gate alone cannot bound action. No desired
crossing or successful support event is supplied as a premise. -/
@[clause "03.14" 2]
theorem result_03_14_2_L698 (Z : PhysicalGlobalData N n T Λ)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (∀ i t, Z.target i t=0 ↔
      assembledInputs Z.data (Z.input t) (Z.pulse t) (Z.state t) i ≤
        Z.data.activity.g*pool Z.data.activity.σ
          (assembledInputs Z.data (Z.input t) (Z.pulse t) (Z.state t))) ∧
    (∀ (i : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b →
      (∀ t ∈ Icc a b,
        assembledInputs Z.data (Z.input t) (Z.pulse t) (Z.state t) i ≤
          Z.data.activity.g*pool Z.data.activity.σ
            (assembledInputs Z.data (Z.input t) (Z.pulse t) (Z.state t))) →
      ∀ t ∈ Icc a b, 0 ≤ mindActivity (Z.state t) i ∧
        mindActivity (Z.state t) i ≤
          Real.exp (-Z.data.activity.ν*(t-a))*mindActivity (Z.state a) i+
            2*excursion Z i a b) ∧
    InstanceAdmission (mind (parameters noise hn)) ∧
    (∀ ω t, (witness hn G hG ω).target 0 t=0) ∧
    (∀ ω,
      mindActivity ((witness hn G hG ω).state 0) 0=0 ∧
      (witness hn G hG ω).reads.guards true ((witness hn G hG ω).realPath 0) 0<0 ∧
      0 < (witness hn G hG ω).reads.guards false ((witness hn G hG ω).realPath 0) 0 ∧
      ∀ H : ℝ≥0, ((((witness hn G hG ω).native H false).search 0).event)=some (0,0)) ∧
    (∀ H : ℝ≥0, 0 < H →
      (∀ bar : ℝ, 0 < bar → 0 < G.μ {ω | ∃ t ∈ Ioc (0:ℝ) H,
        (gateSearch (witness hn G hG ω) H bar).event=some (t,0)}) ∧
      0 < G.μ {ω | ¬ ∀ t ∈ Icc (0:ℝ) H,
        mindActivity ((witness hn G hG ω).state t) 0 ≤ 0}) ∧
    (∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0,
      (witness hn G hG ω).driver t (.inr (.inl 0))=
        noise*G.brownian (.inr (.inl 0)) t ω) := by
  refine ⟨zero_target_iff Z,?_,admission (parameters noise hn),witness_target_zero hn G hG,
    ?_,?_,witness_original_noise hn G hG⟩
  · intro i a b ha hab hg
    exact original_gate_bound Z i ha hab hg
  · intro ω
    exact ⟨(witness_start hn G hG ω).1,(witness_start hn G hG ω).2.1,
      (witness_start hn G hG ω).2.2,witness_action hn G hG ω⟩
  · intro H hH
    exact ⟨fun bar hb ↦ positive_gate hn G hG H hH hb,noise_cannot_be_deleted hn G hG H hH⟩

end
end MindFormal.A695LearningValue.TargetGate

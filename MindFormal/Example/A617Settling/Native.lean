import MindFormal.Example.A595Continuing.Groups
import MindFormal.Example.A617Settling.Drift
import MindFormal.Run.A617Settling.Activity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! The installed F5 settling member, on the original finite-population
ground. These projections preserve the actual joint world and native records. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def experiment (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) :=
  (A595Continuing.groupFamily .settling ε hε G complete s bits).member a

def native (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) (ω : Ω) :=
  (experiment ε hε G complete s bits a).data.toPhysicalBrownianData.globalData ω

theorem native_coefficients (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) (ω : Ω) :
    (native ε hε G complete s bits a ω).data = coefficients ε := rfl

theorem native_group_identification (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) :
    ∀ᵐ ω ∂G.μ, ∀ a t,
      ((A595Continuing.groupFamily .settling ε hε G complete s bits).data.globalData ω).path a t =
        (native ε hε G complete s bits a ω).path t :=
  admittedGroup_member_path _

theorem native_record_identification (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) :
    let E := A595Continuing.groupFamily .settling ε hε G complete s bits
    ∀ᵐ ω ∂G.μ, ∀ a H,
      (fun c ↦ ((E.data.globalData ω).toFinite H).history (a, c)) =
      ((native ε hε G complete s bits a ω).toFinite H).coupledHistory := by
  filter_upwards [admittedGroup_member_identification
    (A595Continuing.groupFamily .settling ε hε G complete s bits)] with ω hω a H
  exact (hω a H).1

omit [Nonempty A] in
theorem original_activity_loading (ε : ℝ)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (a : A) (t : ℝ≥0) (ω : Ω) :
    ((A595Continuing.groupConstantNoise .settling ε a).noise G).driver.path t ω
      (.inr (.inl 0)) = ε * G.brownian (a, .inr (.inl 0)) t ω := by
  simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
    A595Continuing.groupConstantNoise, A595Continuing.groupMind, A595Continuing.mind,
    UnconfinedLearning.mind, Fintype.sum_prod_type]

theorem native_activity_innovation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      (native ε hε G complete s bits a ω).driver t (.inr (.inl 0)) =
        ε * G.brownian (a, .inr (.inl 0)) t ω := by
  filter_upwards [physicalBrownian_global_identification
    (experiment ε hε G complete s bits a).data.toPhysicalNoiseData] with ω hω t
  have he := congrArg (fun z ↦ z (.inr (.inl 0))) (hω.1 t)
  exact he.trans (original_activity_loading ε G a t ω)

end
end MindFormal.A617Settling

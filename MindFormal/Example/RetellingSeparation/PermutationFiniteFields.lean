import MindFormal.Example.RetellingSeparation.PermutationStrict
import MindFormal.Run.RetellingSeparation.CouplingCertificate
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (swap : Bool) (ω : Ω)
local notation "P" => experiment s hs G hG Use.original false false Symmetric.preparation
local notation "Q" => permutedSeparationExperiment s hs G hG swap
local notation "R" => StateExperiment.supportHistory P ω
local notation "S" => StateExperiment.supportHistory Q ω
local notation "D" => PhysicalGlobalData.toFinite R horizon
local notation "E" => PhysicalGlobalData.toFinite S horizon
local notation "e" => separationPermutation swap

theorem separation_finite_data : (E).data = (D).data := Eq.refl (mind s).drift
theorem separation_finite_start : (E).start.val = state e (D).start.val := rfl
theorem separation_finite_pause : (E).pause = (D).pause :=
  Eq.refl (mind s).pause
theorem separation_finite_driver
    (hW : ∀ t ≤ horizon, (S).driver t = state e ((R).driver t)) :
    ∀ t, (E).driver t = state e ((D).driver t) :=
  fun t ↦ hW ⟨t, t.property.1⟩ t.property.2
theorem separation_finite_guards :
    ∀ c X i, (E).guard c (physicalPermute e X) i = (D).guard c X (e i) :=
  fun c X i ↦ separation_guards s swap c X i
theorem separation_finite_scores :
    ∀ c X i, (E).score c (physicalPermute e X) i = (D).score c X (e i) :=
  fun c X i ↦ separation_scores s swap c X i
theorem separation_finite_reward
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω) :
    ∀ h k : ClockHistories 15, (∀ c, historyPermuted e (h c).val (k c).val) →
      ∀ t ∈ Icc 0 (horizon : ℝ), (D).data.reward ((E).world.input (k false).val t) =
        (D).data.reward ((D).world.input (h false).val t) :=
  fun h k hk t _ht ↦ separation_reward_transport s hs G hG swap ω hP hQ h k hk t
end
end MindFormal.RetellingSeparation

import MindFormal.Example.RetellingSeparation.PermutationFields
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

theorem separation_finite_strict
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (c : Bool) (m : ℕ) (t : ℝ) (i : Contents)
    (he : ((((R).toFinite horizon).observe ((R).toFinite horizon).coupledPath c).search m).event =
      some (t, i))
    (j : Contents) (hj : j ≠ i)
    (hq : 0 ≤ ((R).toFinite horizon).guard c
      (((R).toFinite horizon).coupledPath.IccExtend horizon.property t) j) :
    ((R).toFinite horizon).score c
      (((R).toFinite horizon).coupledPath.IccExtend horizon.property t) j <
    ((R).toFinite horizon).score c
      (((R).toFinite horizon).coupledPath.IccExtend horizon.property t) i := by
  have he' : (((R).native horizon c).search m).event=some (t,i) :=
    (physicalGlobal_native_event R horizon c m).trans he
  have ht0 : 0 ≤ t :=
    (mul_nonneg (Nat.cast_nonneg m) (((R).native horizon c).positive_pause.le)).trans
      (native_event_time_lower _ m t i he')
  have htH := (((R).native horizon c).search m).attained t i he' |>.2.1
  change (R).reads.guards c (((R).toFinite horizon).coupledPath.IccExtend _ t) j ≥ 0 at hq
  change (R).reads.scores c (((R).toFinite horizon).coupledPath.IccExtend _ t) j <
    (R).reads.scores c (((R).toFinite horizon).coupledPath.IccExtend _ t) i
  rw [← physicalGlobal_realPath_eq R horizon t ⟨ht0,htH⟩] at hq ⊢
  exact Symmetric.original_native_strict s hs G hG ω hP hb c m t i he' j hj hq

end
end MindFormal.RetellingSeparation

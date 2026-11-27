import MindFormal.Run.CompanionNativeSupport.RemoveDrift
import MindFormal.Run.ScalarTargetComparison
import MindFormal.Tools.A773ChangeOfMeasure.PolarPair
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory A695LearningValue A773ChangeOfMeasure A699Shared AccessibleOutcome
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem decayScalar_eq_scalarOU (H : ℝ≥0) (ν : ℝ≥0) (start : ℝ)
    (w : C(HorizonTime (H : ℝ), ℝ)) :
    decayScalar H ν start w = scalarOU H.coe_nonneg ν 0 start w := by
  have hz : scalarPrimitive H.coe_nonneg (fun _ : ℝ ↦ (ν : ℝ) * 0)
      (intervalIntegrable_const.const_mul _) = 0 := by
    ext t
    simp [scalarPrimitive]
  simp only [decayScalar,movingScalar,hz,add_zero]

/-- Every auxiliary activity is its own reflected decaying scalar. This
is proved from the full native equation; no activity path is supplied. -/
theorem auxiliary_activity (F : FinitePathSystem N n T Λ (Noisy N n T))
    (H : ℝ≥0) (w : CompactSources H (Noisy N n T)) (i : Fin N) :
    pathCoordinate (physicalPathValue ((auxiliarySystem F).path H w)) (.inr (.inl i)) =
      decayScalar H ⟨F.data.activity.ν,F.data.activity.ν_pos.le⟩
        (mindActivity F.start.val i)
        (pathCoordinate ((auxiliarySystem F).driver H w) (.inr (.inl i))) := by
  let D := (auxiliarySystem F).finite H w
  ext t
  have hh := physical_scalar_comparison D i (lo := 0) (hi := 0) t (by
    intro s _
    have hz : D.scalarTarget D.coupledHistory i s = 0 :=
      auxTarget_zero F.data _ _ _ i
    rw [hz]
    exact ⟨le_rfl,le_rfl⟩)
  rw [decayScalar_eq_scalarOU]
  exact le_antisymm hh.2 hh.1

/-- Each signed auxiliary value is its original start plus its own
loaded innovation. D4 and both native histories remain in the same run. -/
theorem auxiliary_value (F : FinitePathSystem N n T Λ (Noisy N n T))
    (H : ℝ≥0) (w : CompactSources H (Noisy N n T))
    (i : Fin N) (b : Fin n) (a : T) (t : HorizonTime (H : ℝ)) :
    ((auxiliarySystem F).path H w t).val (.inr (.inr (.inl (i,b,a)))) =
      F.start.val (.inr (.inr (.inl (i,b,a)))) +
        (auxiliarySystem F).driver H w t (.inr (.inr (.inl (i,b,a)))) := by
  let D := (auxiliarySystem F).finite H w
  change D.response D.coupledHistory t (.inr (.inr (.inl (i,b,a)))) =
    D.start.val (.inr (.inr (.inl (i,b,a)))) + D.driver t (.inr (.inr (.inl (i,b,a))))
  have he := physical_response_coordinate D D.coupledHistory t (.inr (.inr (.inl (i,b,a))))
  simpa only [show D.data = auxData F.data from rfl,assembledDrift_auxData,auxDrift,
    Sum.elim_inr,Sum.elim_inl,mindFloor,Bool.false_eq_true,ite_false,
    intervalIntegral.integral_zero,add_zero]
    using he

end
end MindFormal.CompanionNativeSupport

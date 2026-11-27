import MindFormal.Run.A695LearningValue.FinitePathMap
import MindFormal.Run.AccessibleOutcome.Coordinates
import MindFormal.Tools.A695LearningValue.ProgressiveChangePrice

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory AccessibleOutcome
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The joint compact corrected sources produce exactly the old loaded
driver minus the loaded time integral of the control. All original rows,
including the zero D4 rows, are covered by the primitive matrix identity. -/
theorem FinitePathSystem.corrected_driver
    (F : FinitePathSystem N n T Λ (Noisy N n T)) (H : ℝ≥0)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (hload : ∀ v : Noisy N n T → ℝ, ∀ c,
      (∑ j, F.matrix c j*v j)=fullLoading (Λ := Λ) S v c)
    (u : ℝ≥0 → Noisy N n T → ℝ)
    (hi : IntervalIntegrable (fun s : ℝ ↦ u s.toNNReal) volume 0 (H : ℝ))
    (b : Noisy N n T → ℝ≥0 → ℝ) (hb : ∀ j, b j 0=0)
    (w : CompactSources H (Noisy N n T))
    (hw : ∀ j t, w j t=b j t-∫ s in Ioc 0 (t : ℝ≥0), u s j ∂timeMeasure)
    (t : HorizonTime (H : ℝ)) :
    F.driver H w t=fullLoading S (fun j ↦ b j ⟨t,t.property.1⟩)-
      ∫ s in (0 : ℝ)..(t : ℝ), fullLoading S (u s.toNNReal) := by
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc (0 : ℝ) H := by
    rw [uIcc_of_le t.property.1,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  have hit := hi.mono_set hsub
  have he : (fun j ↦ w j ⟨⟨t,t.property.1⟩,bot_le,t.property.2⟩-w j ⟨0,bot_le,bot_le⟩) =
      (fun j ↦ b j ⟨t,t.property.1⟩) - ∫ s in (0 : ℝ)..(t : ℝ), u s.toNNReal := by
    funext j
    rw [hw j _,hw j _]
    simp only [hb,Ioc_self,Measure.restrict_empty,integral_zero_measure,sub_zero]
    change b j ⟨t,t.property.1⟩-(∫ s in Ioc 0 (⟨t,t.property.1⟩ : ℝ≥0), u s j ∂timeMeasure)=
      b j ⟨t,t.property.1⟩-(∫ s in (0 : ℝ)..(t : ℝ), u s.toNNReal) j
    rw [setIntegral_Ioc_timeMeasure]
    apply congrArg (b j ⟨t,t.property.1⟩-·)
    change (∫ x in (0 : ℝ)..(t : ℝ), u x.toNNReal j)=
      (∫ x in (0 : ℝ)..(t : ℝ), u x.toNNReal) j
    simpa only [ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj j : (Noisy N n T → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hit)
  calc
    _ = fullLoading S (fun j ↦
        w j ⟨⟨t,t.property.1⟩,bot_le,t.property.2⟩-w j ⟨0,bot_le,bot_le⟩) :=
      funext fun c ↦ hload _ c
    _ = _ := by
      rw [he,map_sub,← (fullLoading (Λ := Λ) S).intervalIntegral_comp_comm hit]

end
end MindFormal.A695LearningValue

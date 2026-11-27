import MindFormal.Run.A695LearningValue.ProgressivePulse

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

omit [Fintype T] [Fintype Λ] in
/-- Forgetting physical sign proofs is measurable on compact continuous
paths; it preserves every physical coordinate. -/
theorem measurable_physicalPathValue [Finite T] [Finite Λ] (H : ℝ) :
    Measurable (physicalPathValue (H := H) (N := N) (n := n) (T := T) (Λ := Λ)) := by
  let := Fintype.ofFinite T
  let := Fintype.ofFinite Λ
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact continuous_subtype_val.measurable.comp (ContinuousMap.measurable_eval t)

/-- The actual finite native path, with only the physical sign proofs
forgotten. Its compact supremum norm is finite for every realization. -/
def nativeCompactPath (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) :=
  physicalPathValue (G.toFinite H).coupledPath

theorem nativeCompactPath_eval (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (t : HorizonTime (H : ℝ)) :
    nativeCompactPath G H t=(G.path ⟨t,t.property.1⟩).val := by
  rw [physicalGlobal_path_eq G H ⟨t,t.property.1⟩ t.property.2]
  rfl

/-- The compact full native path is a measurable random continuous path.
This follows from original native adaptation at each evaluation time. -/
theorem nativeCompactPath_measurable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) :
    Measurable (fun ω ↦ nativeCompactPath (S.globalData ω) H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  simp only [nativeCompactPath_eval]
  exact continuous_subtype_val.measurable.comp
    (((physicalBrownian_adapted_stopping S).1 ⟨t,t.property.1⟩).mono
      (S.filtration.le _) le_rfl)

end
end MindFormal.A695LearningValue

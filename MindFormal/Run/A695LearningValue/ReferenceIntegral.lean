import MindFormal.Run.ResponsivePerturbation.Reference

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The native zero-driver reference has no activity-floor push. Its
complete coordinate integral is derived from the native reference solver. -/
theorem native_reference_integral (R : PhysicalGlobalData N n T Λ) (hz : R.driver = 0)
    {t : ℝ} (ht : 0 ≤ t) (c : CoordinateIndex (Fin N) n T Λ) :
    R.state t c = R.state 0 c+
      ∫ s in (0 : ℝ)..t,assembledDrift R.data (R.input s) (R.pulse s) (R.state s) c := by
  let H : ℝ≥0 := ⟨t,ht⟩
  let L := ResponsivePerturbation.reference R hz H
  let τ : HorizonTime (H : ℝ) := ⟨t,ht,le_rfl⟩
  have hi := L.integrable
  have hp := (ContinuousLinearMap.proj c :
    MindState (Fin N) n T Λ →L[ℝ] ℝ).intervalIntegral_comp_comm hi
  change (∫ s in (0 : ℝ)..t,learningForcing R.data H.property L.input L.mode L.path s c) =
    (∫ s in (0 : ℝ)..t,learningForcing R.data H.property L.input L.mode L.path s) c at hp
  have he : L.path τ c = L.start.val c+
      (∫ s in (0 : ℝ)..t,learningForcing R.data H.property L.input L.mode L.path s) c := by
    conv_lhs => rw [learningReference_floor_inactive L]
    change L.start.val c+_+0 = _
    rw [add_zero]
    rfl
  have hs : L.path τ c = R.state t c := by
    have hh := congrFun (ResponsivePerturbation.reference_state R hz H t ⟨ht,le_rfl⟩) c
    have hx : L.path.IccExtend H.property t = L.path τ :=
      Set.IccExtend_of_mem H.property L.path ⟨ht,le_rfl⟩
    exact (congrFun hx c).symm.trans hh
  rw [hs,← hp] at he
  rw [physicalGlobal_state_zero R]
  convert he using 1
  change R.start.val c+_ = R.start.val c+_
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro s hs
  dsimp only [learningForcing]
  have hm := ResponsivePerturbation.reference_input_mode R hz H s ⟨hs.1.le,hs.2.le⟩
  rw [hm.1,hm.2,ResponsivePerturbation.reference_state R hz H s ⟨hs.1.le,hs.2.le⟩]

end
end MindFormal.A695LearningValue

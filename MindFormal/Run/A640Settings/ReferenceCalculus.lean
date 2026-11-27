import MindFormal.Run.ReferenceEnclosure
import MindFormal.Tools.A640Settings.RightExtension

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem reference_hasDerivAt_interior {d : MindDriftData (Fin N) n T Λ}
    (hd : PhysicalCoefficientRegularity d) {H : ℝ≥0} (R : LearningReference d H)
    (hc : ContinuousOn R.input (Ico 0 (H:ℝ))) (hq : ContinuousOn R.mode (Ico 0 (H:ℝ)))
    {t : ℝ} (ht : t∈Ioo 0 (H:ℝ)) :
    HasDerivAt (R.path.IccExtend H.coe_nonneg)
      (assembledDrift d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)) t := by
  let x := R.path.IccExtend H.coe_nonneg
  let F := learningForcing d H.coe_nonneg R.input R.mode R.path
  have hG : ContinuousOn (fun s ↦ extendedCompleteDrift d (R.input s,R.mode s,x s)) (Ico 0 (H:ℝ)) :=
    (assembledDrift_localLipschitz (extendMindData d)
      (extendMindData_regular d hd)).continuous.comp_continuousOn
        (hc.prodMk (hq.prodMk x.continuous.continuousOn))
  have he : EqOn F (fun s ↦ extendedCompleteDrift d (R.input s,R.mode s,x s)) (Ico 0 (H:ℝ)) := by
    intro s hs
    exact (extendMindData_drift_eq d _ _ _ (R.input_nonnegative s ⟨hs.1,hs.2.le⟩)
      (R.mode_binary s ⟨hs.1,hs.2.le⟩) (R.physical _).2).symm
  have hFc : ContinuousAt F t := by
    apply (hG.continuousAt (Ico_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq
    filter_upwards [Ico_mem_nhds ht.1 ht.2] with s hs
    exact he hs
  have hi : IntervalIntegrable F volume 0 t := R.integrable.mono_set (by
    rw [uIcc_of_le ht.1.le,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl ht.2.le)
  have hFm : StronglyMeasurableAtFilter F (nhds t) volume :=
    ⟨Ioc 0 (H:ℝ),Ioc_mem_nhds ht.1 ht.2,R.integrable.1.aestronglyMeasurable⟩
  have hh : HasDerivAt (fun s ↦ R.start.val+∫ u in (0:ℝ)..s,F u) (F t) t :=
    (intervalIntegral.integral_hasDerivAt_right hi hFm hFc).const_add _
  have hp (s : ℝ) (hs : s∈Icc 0 (H:ℝ)) : x s=R.start.val+∫ u in (0:ℝ)..s,F u := by
    have hz := congrArg (fun p : C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ) ↦ p ⟨s,hs⟩)
      (learningReference_floor_inactive R)
    change R.path ⟨s,hs⟩=R.start.val+(∫ u in (0:ℝ)..s,F u)+0 at hz
    simpa only [x,ContinuousMap.coe_IccExtend,IccExtend_of_mem H.coe_nonneg _ hs,add_zero] using hz
  apply hh.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact hp s hs

end
end MindFormal.A640Settings

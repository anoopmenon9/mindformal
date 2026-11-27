import MindFormal.Tools.A617Judgment.EpisodeWeightedOccupation
set_option linter.style.header false

/-! The constructed averaged row solves its ODE. Its scalar coordinates
inherit absolute continuity and the same velocity budget in Euclidean norm. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem learningRow_hasDerivAt (A : E →L[ℝ] E) (m : ℝ) (f : E) (t : ℝ) :
    HasDerivAt (learningRow A m f) (learningVelocity A m f t) t :=
  ((learningVelocity_continuous A m f).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem learningRow_continuous (A : E →L[ℝ] E) (m : ℝ) (f : E) :
    Continuous (learningRow A m f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (learningRow_hasDerivAt A m f t).continuousAt

theorem learningRow_commute (A : E →L[ℝ] E) (m : ℝ) (f : E) (t : ℝ) :
    A (learningRow A m f t) = learningRow A m (A f) t := by
  unfold learningRow
  rw [← A.intervalIntegral_comp_comm ((learningVelocity_continuous A m f).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s _
  simp [learningVelocity,decay_commute]

theorem learningRow_ode (A : E →L[ℝ] E) (m : ℝ) (f : E) (t : ℝ) :
    HasDerivAt (learningRow A m f) (m • (f-A (learningRow A m f t))) t := by
  rw [learningRow_commute,learningRow_on_range]
  simpa only [sub_sub_cancel,learningVelocity] using learningRow_hasDerivAt A m f t

variable {I : Type*} [Fintype I]

theorem learningRow_coordinate_ac (A : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (m : ℝ) (f : EuclideanSpace ℝ I) (T : ℝ) (i : I) :
    AbsolutelyContinuousOnInterval (fun t ↦ learningRow A m f t i) 0 T := by
  have he : (fun t ↦ learningRow A m f t i) =
      (fun t ↦ ∫ s in 0..t, learningVelocity A m f s i) := by
    funext t
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i).intervalIntegral_comp_comm
      ((learningVelocity_continuous A m f).intervalIntegrable 0 t)).symm
  rw [he]
  apply IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
  · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i).continuous.comp
      (learningVelocity_continuous A m f)).intervalIntegrable 0 T
  · exact left_mem_uIcc

theorem learningRow_coordinate_bounds (A : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    {c m : ℝ} (hc : 0 < c) (hm : 0 ≤ m)
    (hA : ∀ v : EuclideanSpace ℝ I, c*‖v‖^2 ≤ ⟪v,A v⟫)
    (f : EuclideanSpace ℝ I) {T : ℝ} (hT : 0 ≤ T) (i : I) :
    |learningRow A m f T i| ≤ ‖f‖/c ∧
      (∫ s in 0..T, |deriv (fun t ↦ learningRow A m f t i) s|) ≤ ‖f‖/c := by
  have hd (s : ℝ) : deriv (fun t ↦ learningRow A m f t i) s =
      learningVelocity A m f s i :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s
      (learningRow_hasDerivAt A m f s)).deriv
  refine ⟨?_,?_⟩
  · exact (show |learningRow A m f T i| ≤ ‖learningRow A m f T‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (learningRow A m f T) i).trans
      (learningRow_bound A hc hm hA f hT)
  · simp_rw [hd]
    apply le_trans ?_ (learningVelocity_integral_bound A hc hm hA f hT)
    apply intervalIntegral.integral_mono_on hT
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : I ↦ ℝ) i).continuous.comp
        (learningVelocity_continuous A m f)).abs.intervalIntegrable 0 T)
      ((learningVelocity_continuous A m f).norm.intervalIntegrable 0 T)
    intro s _
    change |learningVelocity A m f s i| ≤ ‖learningVelocity A m f s‖
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (learningVelocity A m f s) i

end
end MindFormal.A617Judgment

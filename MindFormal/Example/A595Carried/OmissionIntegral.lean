import MindFormal.Example.A595Carried.OmissionAcquisition
import MindFormal.Example.A595Carried.OmissionBinding

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory

variable {N : ℕ} (P : Parameters) (D : Display N)

theorem reference_activity_field {t : ℝ} (_ht : 0 ≤ t) (i : Fin N) :
    assembledDrift (reference P D).data ((reference P D).input t)
      ((reference P D).pulse t) ((reference P D).state t) (.inr (.inl i)) =
      (reference P D).target i t-mindActivity ((reference P D).state t) i := by
  change (reference P D).data.activity.ν *
    ((reference P D).target i t-mindActivity ((reference P D).state t) i) = _
  have hν : (reference P D).data.activity.ν = 1 := by
    norm_num [reference,InputProgram.nativeReference,canonicalPresenceData,EquationInstance.drift,
      mind,activity]
  rw [hν,one_mul]

/-- The zero-driver reference's nonnegative convolution already solves
the ordinary activity integral equation. Its floor term is discharged by
that convolution, rather than silently dropped from a reflected equation. -/
theorem reference_integral {t : ℝ} (ht : 0 ≤ t) :
    (reference P D).state t = ∫ s in (0 : ℝ)..t,
      assembledDrift (neutralData N P) (D.input s) 0 ((reference P D).state s) := by
  have hI := physicalGlobal_drift_integrable (reference P D) t ht
  have hfield {s : ℝ} (hs : 0 ≤ s) :
      assembledDrift (reference P D).data ((reference P D).input s)
        ((reference P D).pulse s) ((reference P D).state s) =
      assembledDrift (neutralData N P) (D.input s) 0 ((reference P D).state s) := by
    rw [reference_input P D hs,reference_pulse P D s hs]
    rfl
  have hI' : IntervalIntegrable (fun s ↦
      assembledDrift (neutralData N P) (D.input s) 0 ((reference P D).state s)) volume 0 t :=
    hI.congr (by
      intro s hs
      rw [uIoc_of_le ht] at hs
      exact hfield hs.1.le)
  funext c
  rw [show (∫ s in (0 : ℝ)..t,
      assembledDrift (neutralData N P) (D.input s) 0 ((reference P D).state s)) c =
      ∫ s in (0 : ℝ)..t,
        assembledDrift (neutralData N P) (D.input s) 0 ((reference P D).state s) c from
    ((ContinuousLinearMap.proj c : State N →L[ℝ] ℝ).intervalIntegral_comp_comm hI').symm]
  rcases c with ij | (i | (iba | il))
  · have h := D.program.reference_equation (mind N P 1)
      (admission N P (by norm_num)) (start N) t ht (.inl ij)
    change (reference P D).state t (.inl ij) = 0+_+0 at h
    simp only [zero_add,add_zero] at h
    rw [h]
    exact intervalIntegral.integral_congr_Ioo_of_le ht (fun s hs ↦ congrFun (hfield hs.1.le) _)
  · have h := (expConv_integral (ν := 1) (x₀ := 0) ht
      ((reference P D).target_integrable i ht)).2 0 t le_rfl ht le_rfl
    rw [expConv_zero,sub_zero,← reference_activity_conv P D ht i] at h
    change mindActivity ((reference P D).state t) i = _
    rw [h]
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    dsimp only
    rw [← reference_activity_conv P D hs.1.le i,one_mul,← reference_activity_field P D hs.1.le i]
    exact congrFun (hfield hs.1.le) _
  · have h := D.program.reference_equation (mind N P 1)
      (admission N P (by norm_num)) (start N) t ht (.inr (.inr (.inl iba)))
    change (reference P D).state t (.inr (.inr (.inl iba))) = 0+_+0 at h
    simp only [zero_add,add_zero] at h
    rw [h]
    exact intervalIntegral.integral_congr_Ioo_of_le ht (fun s hs ↦ congrFun (hfield hs.1.le) _)
  · have h := D.program.reference_equation (mind N P 1)
      (admission N P (by norm_num)) (start N) t ht (.inr (.inr (.inr il)))
    change (reference P D).state t (.inr (.inr (.inr il))) = 0+_+0 at h
    simp only [zero_add,add_zero] at h
    rw [h]
    exact intervalIntegral.integral_congr_Ioo_of_le ht (fun s hs ↦ congrFun (hfield hs.1.le) _)

end
end MindFormal.A595Carried.Omission

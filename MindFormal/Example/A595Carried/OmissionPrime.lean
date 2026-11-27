import MindFormal.Example.A595Carried.OmissionPrimeField
import MindFormal.Example.A595Carried.OmissionRestart
import MindFormal.Tools.A595Carried.IntegralBound

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory

namespace Prime
variable (P : Parameters) (D : Display 3) {a d : ℝ}

theorem reference_bound (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hu : ∀ t ∈ Ioo a (a + 1), ∀ i, i ≠ 2 → D.input t i = 0)
    (hw : ∀ t ∈ Icc a (a + 1), ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ 1)
    (h0 : ‖part ((reference P D).state a)‖ ≤ d) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖part ((reference P D).state (a+t))‖ ≤ d*Real.exp 5 := by
  let f : ℝ → State 3 := fun t ↦ part ((reference P D).state (a+t))
  let F : ℝ → State 3 := fun t ↦ part
    (assembledDrift (neutralData 3 P) (D.input (a+t)) 0 ((reference P D).state (a+t)))
  have hf : Continuous f := part.continuous.comp
    ((reference P D).state.continuous.comp (continuous_const.add continuous_id))
  have hi : IntervalIntegrable F volume 0 1 := by
    have h := (reference_field_integrable P D ha (le_add_of_nonneg_right
      (by norm_num : (0 : ℝ) ≤ 1))).comp_add_left a
    have h' : IntervalIntegrable (fun t ↦ assembledDrift (neutralData 3 P)
        (D.input (a+t)) 0 ((reference P D).state (a+t))) volume 0 1 := by
      simpa only [sub_self,add_sub_cancel_left] using h
    exact ⟨part.integrable_comp h'.1,part.integrable_comp h'.2⟩
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      f t=f 0 + ∫ s in (0 : ℝ)..t,F s := by
    have h := congrArg part (reference_restart P D ha ht.1)
    rw [map_add part] at h
    have hc := part.intervalIntegral_comp_comm
      (reference_field_integrable P D ha (le_add_of_nonneg_right ht.1))
    rw [← hc] at h
    have hs : (∫ s in (0 : ℝ)..t,F s)=∫ s in a..(a+t),
        part (assembledDrift (neutralData 3 P) (D.input s) 0 ((reference P D).state s)) := by
      dsimp only [F]
      rw [intervalIntegral.integral_comp_add_left
        (fun s : ℝ ↦ part (assembledDrift (neutralData 3 P) (D.input s) 0
          ((reference P D).state s))) a]
      simp only [add_zero]
    simpa only [f,add_zero,hs] using h
  have hb (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖F t‖ ≤ 5*‖f t‖ := by
    have hc := reference_caps P D (a+t) (add_nonneg ha ht.1.le)
    exact field_bound P _ _
      (fun i ↦ ⟨(hc.1 i).1,(hc.1 i).2.trans (by nlinarith [sq_nonneg P.m])⟩)
      hc.2 (hw (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (hu (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hh := integral_norm_bound hf (by norm_num : (0 : ℝ) ≤ 5) hi he
    (by simpa only [f,add_zero] using h0) hb
  intro t ht
  exact (hh t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [ht.2])) hd)

end Prime
end
end MindFormal.A595Carried.Omission

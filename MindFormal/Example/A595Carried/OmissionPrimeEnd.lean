import MindFormal.Example.A595Carried.OmissionPrime
import MindFormal.Example.A595Carried.OmissionCuts
import MindFormal.Tools.A595Carried.ConvolutionOrder
import MindFormal.Tools.A595Carried.PracticeAlgebra

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open OmissionLeading

namespace Prime
variable (P : Parameters) (D : Display 3) {a d : ℝ}

theorem entering_column (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hu : ∀ t ∈ Ioo a (a + 1), ∀ i, i ≠ 2 → D.input t i = 0)
    (hw : ∀ t ∈ Icc a (a + 1), ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ 1)
    (h0 : ‖part ((reference P D).state a)‖ ≤ d) (i : Fin 3) (hi : i ≠ 2) :
    |mindRelation ((reference P D).state (a + 1)) i 2-
      mindRelation ((reference P D).state a) i 2| ≤ 5*P.m*d*Real.exp 5 := by
  have he := physicalGlobal_increment (reference P D) (.inl (i,2)) rfl ha
    (by linarith : a ≤ a+1)
  change mindRelation ((reference P D).state (a + 1)) i 2-
    mindRelation ((reference P D).state a) i 2=(∫ s in a..(a + 1),
      assembledDrift (reference P D).data ((reference P D).input s)
        ((reference P D).pulse s) ((reference P D).state s) (.inl (i,2)))+(0-0) at he
  rw [sub_self,add_zero] at he
  rw [he]
  apply (intervalIntegral.abs_integral_le_integral_abs (by linarith : a ≤ a+1)).trans
  have hI := physicalGlobal_drift_coordinate_integrable (reference P D) (.inl (i,2)) ha
    (by linarith : a ≤ a+1)
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (by linarith : a ≤ a+1) hI.abs intervalIntegrable_const (by
      intro s hs
      have hcaps := reference_caps P D s (ha.trans hs.1.le)
      rw [reference_input P D (ha.trans hs.1.le),reference_pulse P D s (ha.trans hs.1.le)]
      have hc := column_field_bound P ((reference P D).state s) (D.input s)
        (fun j ↦ ⟨(hcaps.1 j).1,(hcaps.1 j).2.trans (by nlinarith [sq_nonneg P.m])⟩)
        hcaps.2 (hw s ⟨hs.1.le,hs.2.le⟩) i hi (hu s hs i hi)
      have hb := reference_bound P D ha hd hu hw h0 (s-a) ⟨by linarith [hs.1],by linarith [hs.2]⟩
      simp only [add_sub_cancel] at hb
      have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 5*P.m by have hm := P.m_pos; positivity)
      exact hc.trans (by simpa only [mul_assoc] using hm))
  simpa only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,one_mul,mul_assoc] using hh

theorem entering_trace (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hu : ∀ t ∈ Ioo a (a + 1), ∀ i, i ≠ 2 → D.input t i = 0)
    (hw : ∀ t ∈ Icc a (a + 1), ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ 1)
    (h0 : ‖part ((reference P D).state a)‖ ≤ d) (i : Fin 3) (hi : i ≠ 2)
    (hr : mindTrace ((reference P D).state a) i () ≤ d) :
    mindTrace ((reference P D).state (a + 1)) i () ≤ 2*d*Real.exp 5 := by
  have hc : Continuous (fun t ↦ mindActivity ((reference P D).state (a+t)) i) :=
    (continuous_apply _).comp ((reference P D).state.continuous.comp
      (continuous_const.add continuous_id))
  have hh := expConv_mono (x₀' := d) (T' := fun _ : ℝ ↦ d*Real.exp 5)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1) hr
    (hc.intervalIntegrable 0 1) intervalIntegrable_const (by
      intro t ht
      exact ((le_abs_self _).trans (activity_bound _ i hi)).trans
        (reference_bound P D ha hd hu hw h0 t ht))
  rw [reference_trace_restart P D ha (by norm_num : (0 : ℝ) ≤ 1) i]
  have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h5 : 1 ≤ Real.exp 5 := Real.one_le_exp_iff.mpr (by norm_num)
  have hZ := (omission_filter_bounds (by norm_num : (0 : ℝ) ≤ 1)).1
  rw [conv_const] at hh
  nlinarith [mul_le_mul_of_nonneg_right h1 hd,
    mul_le_mul_of_nonneg_left hZ.2 (show 0 ≤ d*Real.exp 5 by positivity),
    mul_le_mul_of_nonneg_left h5 hd]

theorem activity_lower (ha : 0 ≤ a) {K t : ℝ} (hK : 0 ≤ K)
    (hsmall : 9 * K + P.m ^ 2 ≤ 1 / 12) (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : ∀ s ∈ Ioo a (a + 1), D.input s = ![0, 0, 1])
    (hw : ∀ s ∈ Icc a (a + 1), ∀ i j, |mindRelation ((reference P D).state s) i j| ≤ K) :
    Z0 t/4 ≤ mindActivity ((reference P D).state (a+t)) 2 := by
  have hi₀ := ((reference P D).target_integrable 2 (add_nonneg ha ht.1)).mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht.1),uIcc_of_le (add_nonneg ha ht.1)]
    exact Icc_subset_Icc ha le_rfl)
  have hi : IntervalIntegrable (fun s ↦ (reference P D).target 2 (a+s)) volume 0 t := by
    simpa only [sub_self,add_sub_cancel_left] using hi₀.comp_add_left a
  have hh := conv_mono_Ioo ht.1 (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)/4) volume 0 t) hi
    ((reference_caps P D a ha).1 2).1 (by
      intro s hs
      have hst : a+s ∈ Ioo a (a + 1) := ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
      have hp := abs_le.mp (reference_target_perturb P D (by linarith [hs.1]) hK
        (hw (a+s) ⟨hst.1.le,hst.2.le⟩) 2)
      have hb : normalizedTarget 1 0 (D.input (a+s)) 2=(1 : ℝ)/2 := by
        rw [hu (a+s) hst]
        norm_num [normalizedTarget,pool,Fin.sum_univ_three]
      rw [hb] at hp
      norm_num only [Nat.cast_ofNat] at hp
      linarith)
  rw [reference_activity_restart P D ha ht.1 2]
  simpa only [conv_const,mul_zero,zero_mul,zero_add,div_eq_mul_inv,one_mul,mul_comm] using hh

theorem trace_lower (ha : 0 ≤ a) {K : ℝ} (hK : 0 ≤ K) (hsmall : 9 * K + P.m ^ 2 ≤ 1 / 12)
    (hu : ∀ s ∈ Ioo a (a + 1), D.input s = ![0, 0, 1])
    (hw : ∀ s ∈ Icc a (a + 1), ∀ i j, |mindRelation ((reference P D).state s) i j| ≤ K) :
    Z1 1/4 ≤ mindTrace ((reference P D).state (a + 1)) 2 () := by
  have hc : Continuous (fun s ↦ mindActivity ((reference P D).state (a+s)) 2) :=
    (continuous_apply _).comp ((reference P D).state.continuous.comp
      (continuous_const.add continuous_id))
  have hc' : Continuous (fun s : ℝ ↦ Z0 s/4) := by unfold Z0; fun_prop
  have hh := conv_mono_Ioo (by norm_num : (0 : ℝ) ≤ 1) (hc'.intervalIntegrable 0 1)
    (hc.intervalIntegrable 0 1) ((reference_caps P D a ha).2 2).1
    (fun s hs ↦ activity_lower P D ha hK hsmall ⟨hs.1.le,hs.2.le⟩ hu hw)
  rw [reference_trace_restart P D ha (by norm_num : (0 : ℝ) ≤ 1) 2]
  have he : (fun s : ℝ ↦ Z0 s/4)=fun s ↦ (1/4)*Z0 s := by funext; ring
  rw [he,conv_Z0] at hh
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using hh

end Prime
end
end MindFormal.A595Carried.Omission

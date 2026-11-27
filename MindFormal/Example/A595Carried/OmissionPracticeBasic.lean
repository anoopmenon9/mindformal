import MindFormal.Example.A595Carried.OmissionCuts
import MindFormal.Run.A595Carried.NeutralReceiver

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N)

theorem reference_unfed_target {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ K)
    (i : Fin N) (hu : D.input t i = 0) : (reference P D).target i t ≤ N*K := by
  have hp := neutral_prediction_bound ((reference P D).state t) hK (by norm_num : (0:ℝ)≤1)
    (fun j ↦ by
      rw [abs_of_nonneg ((reference_caps P D t ht).1 j).1]
      exact ((reference_caps P D t ht).1 j).2.trans (by nlinarith [sq_nonneg P.m])) hw i
  simp only [mul_one] at hp
  let J := neutralInputs (D.input t) ((reference P D).state t)
  have hJ : ∀ j, 0 ≤ J j := neutral_inputs_nonnegative _ _
  have hi : J i ≤ N*K := by
    dsimp [J,neutralInputs]
    rw [hu,zero_add]
    exact max_le ((le_abs_self _).trans hp) (by positivity)
  have hpool : 1 ≤ pool 1 J := by
    unfold pool
    linarith [Finset.sum_nonneg (fun j (_ : j∈Finset.univ) ↦ hJ j)]
  rw [reference_target P D t ht]
  change max (J i/pool 1 J-P.m^2) 0 ≤ N*K
  apply max_le
  · have hh := div_le_self (hJ i) hpool
    nlinarith [sq_nonneg P.m]
  · positivity

theorem reference_unfed_activity {a t K d : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hd : 0 ≤ d) (i : Fin N)
    (hx : mindActivity ((reference P D).state a) i ≤ d)
    (hu : ∀ s ∈ Icc a (a + t), D.input s i = 0)
    (hw : ∀ s ∈ Icc a (a + t), ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) :
    mindActivity ((reference P D).state (a+t)) i ≤ d+N*K := by
  rw [reference_activity_restart P D ha ht i]
  have hc := ((reference P D).target_integrable i (add_nonneg ha ht)).mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (add_nonneg ha ht)]
    exact Icc_subset_Icc ha le_rfl)
  have hs : IntervalIntegrable (fun s ↦ (reference P D).target i (a+s)) volume 0 t := by
    simpa only [sub_self,add_sub_cancel_left] using hc.comp_add_left a
  have hh := expConv_mono (x₀' := d) (T' := fun _ ↦ (N:ℝ)*K)
    (by norm_num : (0:ℝ)<1) ht hx hs intervalIntegrable_const (by
      intro s hs
      exact reference_unfed_target P D (by linarith [hs.1]) hK
        (hw (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩) i
        (hu (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩))
  rw [OmissionLeading.conv_const] at hh
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnn := Real.exp_pos (-t)
  dsimp only [OmissionLeading.Z0] at hh
  nlinarith [mul_nonneg hd hnn.le,mul_nonneg (show 0 ≤ (N:ℝ)*K by positivity) hnn.le]

theorem reference_unfed_increment {a t K d : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hK : K ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) (i j : Fin N)
    (hx : mindActivity ((reference P D).state a) i ≤ d)
    (hu : ∀ s ∈ Icc a (a + t), D.input s i = 0)
    (hw : ∀ s ∈ Icc a (a + t), ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) :
    |mindRelation ((reference P D).state (a+t)) i j-
      mindRelation ((reference P D).state a) i j| ≤ P.m*(2*d+3*N*K)*t := by
  have hK0 := hK.1
  have he := physicalGlobal_increment (reference P D) (.inl (i,j)) rfl ha
    (le_add_of_nonneg_right ht)
  change mindRelation ((reference P D).state (a+t)) i j-
    mindRelation ((reference P D).state a) i j=(∫ s in a..(a+t),
      assembledDrift (reference P D).data ((reference P D).input s)
        ((reference P D).pulse s) ((reference P D).state s) (.inl (i,j)))+(0-0) at he
  rw [sub_self,add_zero] at he
  rw [he]
  apply (intervalIntegral.abs_integral_le_integral_abs (le_add_of_nonneg_right ht)).trans
  have hi := physicalGlobal_drift_coordinate_integrable (reference P D) (.inl (i,j)) ha
    (le_add_of_nonneg_right ht)
  have hm : (∫ s in a..(a+t),|assembledDrift (reference P D).data ((reference P D).input s)
      ((reference P D).pulse s) ((reference P D).state s) (.inl (i,j))|) ≤
      ∫ _ in a..(a+t),P.m*(2*d+3*N*K) := by
    apply intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right ht)
      hi.abs intervalIntegrable_const
    intro s hs
    have hx' := reference_unfed_activity P D ha (sub_nonneg.mpr hs.1) hK.1 hd i hx
      (fun z hz ↦ hu z ⟨hz.1,by linarith [hz.2,hs.2]⟩)
      (fun z hz ↦ hw z ⟨hz.1,by linarith [hz.2,hs.2]⟩)
    simp only [add_sub_cancel] at hx'
    rw [reference_relation_field P D s (ha.trans hs.1),hu s hs,zero_sub]
    have hb := neutral_unfed_write_bound ((reference P D).state s) P.m_pos.le
      P.β_pos.le P.β_lt_one.le hK.1 (show 0 ≤ d+N*K by positivity)
      (fun l ↦ ⟨((reference_caps P D s (ha.trans hs.1)).1 l).1,
        ((reference_caps P D s (ha.trans hs.1)).1 l).2.trans (by nlinarith [sq_nonneg P.m])⟩)
      (reference_caps P D s (ha.trans hs.1)).2 (hw s hs) i j hx'
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ P.m_pos.le
    nlinarith [mul_nonneg (show 0 ≤ d+N*K by positivity) (show 0 ≤ 1-K by linarith [hK.2])]
  simpa only [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,mul_comm] using hm

end
end MindFormal.A595Carried.Omission

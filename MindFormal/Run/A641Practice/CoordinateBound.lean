import MindFormal.Run.ActualWriting
import MindFormal.Tools.ReceiptTiming.IntegralGronwall

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ A : Type*} [Fintype T] [Fintype Λ] [Fintype A]

/-- A finite collection of signed original coordinates, without any
artificial boundary, obeys its complete linear-growth envelope. -/
theorem coordinate_bound (G : PhysicalGlobalData N n T Λ)
    (c : A → CoordinateIndex (Fin N) n T Λ) (hc : ∀ a,mindFloor (c a)=false)
    {H start noise forcing rate : ℝ} (hH : 0≤ H) (hs : 0≤ start) (hn : 0≤ noise)
    (hf : 0≤ forcing) (hr : 0≤ rate)
    (hstart : ∀ a,|G.state 0 (c a)|≤ start)
    (hnoise : ∀ t∈Icc 0 H,∀ a,|G.driver t.toNNReal (c a)|≤ noise)
    (hfield : ∀ t∈Icc 0 H,∀ a,
      |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (c a)|≤
        forcing+rate*‖fun a ↦ G.state t (c a)‖) :
    ∀ t∈Icc 0 H,‖fun a ↦ G.state t (c a)‖≤
      (start+noise+forcing*H)*Real.exp (rate*t) := by
  let f : ℝ → A → ℝ := fun t a ↦ G.state t (c a)
  have hfcont : Continuous f := by
    apply continuous_pi
    intro a
    exact (continuous_apply (c a)).comp G.state.continuous
  have hineq : ∀ t∈Icc 0 H,‖f t‖≤ start+noise+forcing*H+
      ∫ s in (0:ℝ)..t,rate*‖f s‖ := by
    intro t ht
    have hB : 0≤ start+noise+forcing*H+∫ s in (0:ℝ)..t,rate*‖f s‖ := by
      exact add_nonneg (add_nonneg (add_nonneg hs hn) (mul_nonneg hf hH))
        (intervalIntegral.integral_nonneg ht.1 (fun s _ ↦ mul_nonneg hr (norm_nonneg _)))
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro a
    have hi := physicalGlobal_drift_coordinate_integrable G (c a) le_rfl ht.1
    have he := physicalGlobal_increment G (c a) (hc a) le_rfl ht.1
    simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at he
    have hbound : |∫ s in (0:ℝ)..t,
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (c a)|≤
        forcing*t+∫ s in (0:ℝ)..t,rate*‖f s‖ := by
      calc
        _ ≤ ∫ s in (0:ℝ)..t,|assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (c a)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0:ℝ)..t,(forcing+rate*‖f s‖) := by
          apply intervalIntegral.integral_mono_on ht.1 hi.abs
            ((continuous_const.add (hfcont.norm.const_mul rate)).intervalIntegrable 0 t)
          intro s hs'
          exact hfield s ⟨hs'.1,hs'.2.trans ht.2⟩ a
        _ = forcing*t+∫ s in (0:ℝ)..t,rate*‖f s‖ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hfcont.norm.const_mul rate).intervalIntegrable 0 t)]
          simp [mul_comm]
    have hx : f t a=G.state 0 (c a)+
        (∫ s in (0:ℝ)..t,assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (c a))+
          G.driver t.toNNReal (c a) := by dsimp only [f];linarith only [he]
    rw [Real.norm_eq_abs,hx]
    calc
      _ ≤ |G.state 0 (c a)|+
          |∫ s in (0:ℝ)..t,assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (c a)|+
          |G.driver t.toNNReal (c a)| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ start+(forcing*t+∫ s in (0:ℝ)..t,rate*‖f s‖)+noise :=
        add_le_add (add_le_add (hstart a) hbound) (hnoise t ht a)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ht.2 hf]
  have hg := ReceiptTiming.integral_gronwall hH (fun _ ↦ rate) (fun t ↦ ‖f t‖)
    continuous_const hfcont.norm (fun _ _ ↦ hr) hineq
  intro t ht
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hg t ht

/-- A bounded complete drift controls the motion of an unreflected signed
coordinate, retaining its original innovation. -/
theorem coordinate_movement (G : PhysicalGlobalData N n T Λ)
    (c : CoordinateIndex (Fin N) n T Λ) (hc : mindFloor c=false)
    {t forcing noise : ℝ} (ht : 0 ≤ t)
    (hnoise : |G.driver t.toNNReal c| ≤ noise)
    (hfield : ∀ s∈Icc 0 t,|assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ forcing) :
    |G.state t c-G.state 0 c| ≤ forcing*t+noise := by
  have he := physicalGlobal_increment G c hc le_rfl ht
  simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at he
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hnoise
  calc
    _ ≤ ∫ s in (0:ℝ)..t,|assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| :=
      intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ _ in (0:ℝ)..t,forcing := intervalIntegral.integral_mono_on ht
      (physicalGlobal_drift_coordinate_integrable G c le_rfl ht).abs intervalIntegrable_const hfield
    _ = forcing*t := by simp [mul_comm]

end
end MindFormal.A641Practice

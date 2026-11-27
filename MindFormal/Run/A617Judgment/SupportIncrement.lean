import MindFormal.Run.ActualWriting
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem native_increment_envelope (G : PhysicalGlobalData N n T Λ)
    (c : CoordinateIndex (Fin N) n T Λ) (hc : mindFloor c = false)
    {a t b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (F : ℝ → ℝ) (hF : Continuous F)
    (hd : ∀ s ∈ Ioo a (a + t),
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ F (s - a))
    (hn : |G.driver (a + t).toNNReal c - G.driver a.toNNReal c| ≤ b) :
    |G.state (a+t) c-G.state a c| ≤ (∫ s in 0..t,F s)+b := by
  have hat : a ≤ a+t := le_add_of_nonneg_right ht
  rw [physicalGlobal_increment G c hc ha hat]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hn
  have hb : |∫ s in a..(a+t),
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤
      ∫ s in a..(a+t),F (s-a) := by
    apply (intervalIntegral.abs_integral_le_integral_abs hat).trans
    apply intervalIntegral.integral_mono_on_of_le_Ioo hat
      (physicalGlobal_drift_coordinate_integrable G c ha hat).abs
      ((hF.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    exact hd
  have hs := intervalIntegral.integral_comp_add_left (fun s ↦ F (s-a)) a (a:=0) (b:=t)
  simp only [add_zero,add_sub_cancel_left] at hs
  rw [← hs] at hb
  exact hb

end
end MindFormal.A617Judgment

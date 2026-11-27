import MindFormal.Run.A695LearningValue.ControlledCorridor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The controlled comparison on every native prefix. The reference
restriction retains precisely its derived nonzero driver. -/
theorem controlled_prefix_corridor (G : PhysicalGlobalData N n T Λ) {H : ℝ≥0}
    (R : ControlledPath G.data H) {a : ℝ≥0} (ha : a ≤ H) {U B C d0 dw Δu Δq : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw)
    (hΔu : 0 ≤ Δu) (hΔq : 0 ≤ Δq) (href : ∀ t, ‖R.path t‖ ≤ B)
    (hinput : ∀ t ∈ Icc 0 (a : ℝ), ‖G.input t‖ ≤ U)
    (hrefinput : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U)
    (hstart : ‖G.start.val - R.start.val‖ ≤ d0)
    (hdriver : ∀ t : ℝ≥0, t ≤ a →
      ‖G.driver t - (R.requiredDriver G.regular).IccExtend H.coe_nonneg (t : ℝ)‖ ≤ dw)
    (hinput_error : ∀ t ∈ Icc 0 (a : ℝ), (∫ s in (0 : ℝ)..t, ‖G.input s - R.input s‖) ≤ Δu)
    (hfocus_error : ∀ t ∈ Icc 0 (a : ℝ), (∫ s in (0 : ℝ)..t, ‖G.pulse s - R.mode s‖) ≤ Δq)
    (hclose : learningCorridorError G.data G.regular H U B C d0 dw Δu Δq < C) :
    ∀ t ∈ Icc 0 (a : ℝ), ‖G.state t - R.path.IccExtend H.coe_nonneg t‖ ≤
      learningCorridorError G.data G.regular H U B C d0 dw Δu Δq := by
  let D := G.toFinite a
  let R' := R.prefix a ha
  have hmono := learningCorridorError_mono G.data G.regular (U := U) (B := B) (C := C)
    (show (a : ℝ) ≤ H by exact_mod_cast ha) hd0 hdw hΔu hΔq
  have hi (t : ℝ) (ht : t ∈ Icc 0 (a : ℝ)) : D.coupledInput t = G.input t :=
    (physicalGlobal_input_eq G a t ht).symm
  have hq (t : ℝ) (ht : t ∈ Icc 0 (a : ℝ)) : D.coupledMode t = G.pulse t :=
    funext (fun i ↦ (physicalGlobal_pulse_eq G a t ht i).symm)
  have hc := coupled_controlled_corridor D R' hU hB hC hd0 hdw hΔu hΔq
    (fun t ↦ href _) (fun t ht ↦ by rw [hi t ht]; exact hinput t ht)
    (fun t ht ↦ hrefinput t ⟨ht.1, ht.2.trans (by exact_mod_cast ha)⟩) hstart
    (fun t ↦ by
      have hr : R'.requiredDriver G.regular t =
          (R.requiredDriver G.regular).IccExtend H.coe_nonneg (t : ℝ) := by
        rw [R.requiredDriver_prefix G.regular ha]
        exact (Set.IccExtend_val H.coe_nonneg (R.requiredDriver G.regular)
          ⟨t,t.property.1,t.property.2.trans ha⟩).symm
      rw [hr]
      exact hdriver ⟨t,t.property.1⟩ t.property.2)
    (fun t ↦ by
      have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s - R'.input s‖) =
          (∫ s in (0 : ℝ)..(t : ℝ), ‖G.input s - R.input s‖) := by
        apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
        intro s hs
        dsimp only
        rw [hi s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
        rfl
      rw [he]; exact hinput_error t t.property)
    (fun t ↦ by
      have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s - R'.mode s‖) =
          (∫ s in (0 : ℝ)..(t : ℝ), ‖G.pulse s - R.mode s‖) := by
        apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
        intro s hs
        dsimp only
        rw [hq s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
        rfl
      rw [he]; exact hfocus_error t t.property)
    (hmono.trans_lt hclose)
  intro t ht
  let t' : HorizonTime (a : ℝ) := ⟨t, ht⟩
  have hs : G.state t = D.response D.coupledHistory t' := by
    rw [physicalGlobal_state_eq G a t ht]
    exact Set.IccExtend_val a.2 _ t'
  have hr : R.path.IccExtend H.coe_nonneg t = R'.path t' := by
    rw [← R.prefix_IccExtend ha ht]
    simp only [ContinuousMap.coe_IccExtend]
    rw [Set.IccExtend_of_mem _ _ ht]
  rw [hs, hr]
  exact (hc t').1.trans hmono

end
end MindFormal.A695LearningValue

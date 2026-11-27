import MindFormal.Example.A630NativeMargins.SourceMoments

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

def referenceConstant {γ : ℝ} (hγ : 0 < γ) (negative : Bool) (_H : ℝ≥0) (B : ℝ) : ℝ :=
  fullBoxLipschitz (mind γ 1).drift (reference hγ negative).regular 1 (B+1)

/-- The paragraph-4 corridor specialized to the constructed families.
All world and focus mismatches vanish by their native definitions. -/
theorem sample_corridor {γ ε B S : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (H : ℝ≥0)
    (branch : ∀ t ∈ Icc 0 (H : ℝ), 0 < referenceActivity hγ negative t ∧
      1 / 3 < raw negative ((reference hγ negative).state t))
    (hB : 0 ≤ B) (href : ∀ t, ‖referencePath hγ negative H t‖ ≤ B)
    (ω : Ω)
    (good : (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData.Good ω)
    (hS : 0 ≤ S) (sourceBound : ∀ j, ∀ t ≤ H, |G.brownian j t ω| ≤ S)
    (close : 2 * (ε * S) * Real.exp (2 * referenceConstant hγ negative H B * H) < 1)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    ‖(global hγ hε G hG negative ω).state t - (reference hγ negative).state t‖ ≤
      2 * (ε * S) * Real.exp (2 * referenceConstant hγ negative H B * H) := by
  let P := global hγ hε G hG negative ω
  let D := P.toFinite H
  let R := continuingReference (ε := ε) hγ negative H branch
  have hi s (hs : s ∈ Icc 0 (H : ℝ)) : D.coupledInput s = fun _ ↦ input negative := by
    change (P.toFinite H).world.input ((P.toFinite H).coupledHistory false).val s = _
    rw [← physicalGlobal_input_eq P H s hs]
    exact global_input_on_common hγ hε G hG negative ω good s
  have hq s (hs : s ∈ Icc 0 (H : ℝ)) : D.coupledMode s = 0 := by
    have he := physicalGlobal_pulse_eq P H s hs
    funext i
    change historyPulse (P.pause true) ((P.toFinite H).coupledHistory true).val s i = 0
    rw [← he i, global_focus]
    rfl
  have hdriver (s : HorizonTime (H : ℝ)) : ‖D.driver s‖ ≤ ε * S := by
    have he : D.driver s = P.driver ⟨s,s.property.1⟩ := rfl
    rw [he, global_driver_scale hγ hε G hG negative ω good, driver_coordinates]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le hS)).mpr
    intro c
    rcases c with _ | (_ | (_ | _))
    all_goals
      simp only [Pi.smul_apply, smul_eq_mul, one_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hε]
    · exact mul_le_mul_of_nonneg_left (sourceBound 0 _ s.property.2) hε.le
    · exact mul_le_mul_of_nonneg_left (sourceBound 1 _ s.property.2) hε.le
    · exact mul_le_mul_of_nonneg_left (sourceBound 2 _ s.property.2) hε.le
    · simp only [mul_zero, abs_zero]
      positivity
  have herr : learningCorridorError D.data D.regular H 1 B 1 0 (ε * S) 0 0 =
      2*(ε * S)*Real.exp (2 * referenceConstant hγ negative H B * H) := by
    simp only [learningCorridorError, add_zero, zero_add, mul_zero, referenceConstant]
    rfl
  have hc := coupled_learning_corridor D R (U := 1) (B := B) (C := 1)
    (d0 := 0) (dw := ε * S) (Δu := 0) (Δq := 0) (by norm_num) hB (by norm_num)
    (by norm_num) (mul_nonneg hε.le hS) (by norm_num) (by norm_num)
    href (fun s hs ↦ by
      rw [hi s hs]
      cases negative <;> norm_num [input])
    (fun _ _ ↦ by cases negative <;> norm_num [R, continuingReference, input])
    (by change ‖(start negative).val - (start negative).val‖ ≤ 0; simp) hdriver
    (fun s ↦ by
      have he : (∫ v in (0 : ℝ)..(s : ℝ), ‖D.coupledInput v - R.input v‖) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards [] with v hv
        rw [uIoc_of_le s.property.1] at hv
        rw [hi v ⟨hv.1.le,hv.2.trans s.property.2⟩]
        simp [R, continuingReference]
      exact he.le)
    (fun s ↦ by
      have he : (∫ v in (0 : ℝ)..(s : ℝ), ‖D.coupledMode v - R.mode v‖) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards [] with v hv
        rw [uIoc_of_le s.property.1] at hv
        rw [hq v ⟨hv.1.le,hv.2.trans s.property.2⟩]
        simp [R, continuingReference]
      exact he.le) (by rw [herr]; exact close)
  have hs := physicalGlobal_state_eq P H t ht
  rw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg t =
      D.response D.coupledHistory ⟨t,ht⟩ from Set.IccExtend_val H.coe_nonneg _ ⟨t,ht⟩] at hs
  rw [hs]
  simpa only [R, continuingReference, referencePath, ContinuousMap.coe_mk, herr] using
    (hc ⟨t,ht⟩).1

end
end MindFormal.A630NativeMargins.Learning

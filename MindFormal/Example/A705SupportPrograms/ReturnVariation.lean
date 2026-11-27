import MindFormal.Example.A705SupportPrograms.ReturnCrossing
import MindFormal.Run.ResponsivePerturbation.LinearEquation

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The actual run's first variation on the pre-action window: with the full Jacobian `A(t)` of
the smooth branch along the reference, the linear response `z` to the loaded ground paths
`w` solves `z = ∫ A z + w`, and on each sample path the run at noise `χ` stays within
`χ W e^{Lt}` of the reference with `‖x - ȳ - χ z‖ = O(χ²)` uniformly on the window. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory Metric ResponsiveSearch Filter Topology
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- The Jacobian of the smooth branch along the reference, clamped to the window. -/
def Ajac (t : ℝ) : (Coord → ℝ) →L[ℝ] (Coord → ℝ) :=
  fderiv ℝ preDrift (ybar (projIcc 0 loc.T0 loc.hT0.le t))

theorem Ajac_mem (t : ℝ) : ybar (projIcc 0 loc.T0 loc.hT0.le t) ∈ closedBall s0 loc.r :=
  ybar_ball' _ (projIcc 0 loc.T0 loc.hT0.le t).2

theorem Ajac_continuous : Continuous Ajac :=
  loc.cD.comp_continuous (ybar_continuous.comp (continuous_subtype_val.comp continuous_projIcc)) Ajac_mem

theorem Ajac_bound (t : ℝ) : ‖Ajac t‖ ≤ loc.L := loc.DL _ (Ajac_mem t)

theorem Ajac_eq (t : ℝ) (ht : t ∈ Icc 0 loc.T0) : Ajac t = fderiv ℝ preDrift (ybar t) := by
  unfold Ajac; rw [projIcc_of_mem _ ht]

/-- The linear response to a forcing path. -/
def linSol (w : ℝ → Coord → ℝ) : ℝ → Coord → ℝ :=
  if h : Continuous w ∧ w 0 = 0 then
    Classical.choose (ResponsivePerturbation.linear_equation_exists loc.T0 loc.hT0.le Ajac Ajac_continuous
      ⟨loc.L, loc.hL⟩ (fun t _ ↦ Ajac_bound t) w h.1 h.2)
  else 0

theorem linSol_spec (w : ℝ → Coord → ℝ) (hw : Continuous w) (hw0 : w 0 = 0) :
    Continuous (linSol w) ∧ linSol w 0 = 0 ∧
      ∀ t ∈ Icc 0 loc.T0, linSol w t = (∫ s in (0 : ℝ)..t, Ajac s (linSol w s)) + w t := by
  have h : Continuous w ∧ w 0 = 0 := ⟨hw, hw0⟩
  unfold linSol
  rw [dite_eq_left h]
  exact Classical.choose_spec (ResponsivePerturbation.linear_equation_exists loc.T0 loc.hT0.le Ajac Ajac_continuous
    ⟨loc.L, loc.hL⟩ (fun t _ ↦ Ajac_bound t) w h.1 h.2)

/-- The loaded ground paths, held constant outside `[0, 1]`. -/
def wpath {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord) (ω : Ω) (t : ℝ) : Coord → ℝ :=
  groundPath G ω (max 0 (min t 1))

variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

/-- The deterministic-reply experiment at noise `χ` with the chosen threshold and crossing. -/
abbrev expR (χ : ℝ) (hχ : 0 < χ) : StateExperiment Ω 3 2 Unit Unit Coord :=
  experiment χ hχ C.a (3/10) G hG (discontinuousWorld χ C.a G C.tstar)

/-- Pathwise first variation of the actual run. -/
theorem variation (χ : ℝ) (hχ : 0 < χ) (ω : Ω)
    (hgood : (expR G hG χ hχ).own.data.toPhysicalNoiseData.Good ω)
    (hdrv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ c,
      ((expR G hG χ hχ).supportHistory ω).driver t.toNNReal c = χ * groundPath G ω t c)
    (hwc : Continuous (wpath G ω)) (hw0 : wpath G ω 0 = 0) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ t ∈ Icc 0 loc.T0, ‖wpath G ω t‖ ≤ W)
    (hsmall : χ * W * Real.exp (loc.L * loc.T0) < loc.r / 2) :
    ∀ t ∈ Icc 0 loc.T0,
      ‖((expR G hG χ hχ).supportHistory ω).state t - ybar t‖ ≤ χ * W * Real.exp (loc.L * t) ∧
      ‖((expR G hG χ hχ).supportHistory ω).state t - ybar t - χ • linSol (wpath G ω) t‖ ≤
        loc.K * (χ * W * Real.exp (loc.L * loc.T0)) ^ 2 * loc.T0 * Real.exp (loc.L * loc.T0) := by
  let R := (expR G hG χ hχ).supportHistory ω
  obtain ⟨hzc, -, hzeq⟩ := linSol_spec (wpath G ω) hwc hw0
  have hT := loc.hT01
  have habs : |χ| = χ := abs_of_pos hχ
  have hwin (s : ℝ) (hs : s ∈ Icc 0 loc.T0) : wpath G ω s = groundPath G ω s := by
    unfold wpath; rw [min_eq_left (by linarith [hs.2]), max_eq_right hs.1]
  have hfv := first_variation (F := preDrift) (s0 := s0) (r := loc.r) (L := loc.L) (K := loc.K) (T := loc.T0)
    (χ := χ) (W := W) loc.hr loc.hL loc.hK loc.hT0.le hW0 loc.cF loc.cD loc.DL loc.Lip loc.Tay
    (x := fun t ↦ R.state t) (y := ybar) (w := wpath G ω) (z := linSol (wpath G ω))
    R.state.continuous ybar_continuous hzc ybar_ball (fun t ht ↦ (ref_window _ _ t ht).2) hW
    (fun t ht ↦ by
      rw [hzeq t ht]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      simp only [Ajac_eq s ⟨hs.1, hs.2.trans ht.2⟩])
    (actual_start χ hχ C.a (3/10) G hG _ ω)
    (fun t ht hpre ↦ by
      have hball (s : ℝ) (hs : s ∈ Icc 0 t) : R.state s ∈ closedBall s0 loc.r := by
        have h1 := ybar_ball s ⟨hs.1, hs.2.trans ht.2⟩
        have h2 := hpre s hs
        rw [mem_closedBall, dist_eq_norm] at h1 ⊢
        calc ‖R.state s - s0‖ = ‖(R.state s - ybar s) + (ybar s - s0)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖R.state s - ybar s‖ + ‖ybar s - s0‖ := norm_add_le _ _
          _ ≤ loc.r := by linarith
      have hint : IntervalIntegrable (fun s ↦ preDrift (R.state s)) volume 0 t :=
        (loc.cF.comp R.state.continuous.continuousOn hball).intervalIntegrable_of_Icc ht.1
      funext c
      rw [Pi.add_apply, Pi.add_apply, integral_eval hint c, Pi.smul_apply, smul_eq_mul]
      have h := prefix_eq R χ C.a rfl ht.1
        (fun s hs ↦ discontinuous_input_before χ hχ C.a G hG C.tstar ω hgood s ⟨hs.1, by linarith [hs.2, ht.2]⟩)
        (fun s hs ↦ discontinuous_pulse χ hχ C.a G hG C.tstar ω s ⟨hs.1, by linarith [hs.2, ht.2]⟩)
        (fun s hs ↦ ball_activity_pos (hball s hs)) c
      rw [h, actual_start χ hχ C.a (3/10) G hG _ ω, hdrv t ht.1 (by linarith [ht.2]) c, hwin t ht]
      rfl)
    (by rw [habs]; exact hsmall)
  intro t ht
  obtain ⟨h1, -, h3⟩ := hfv t ht
  rw [habs] at h1 h3
  exact ⟨h1, h3⟩

end
end MindFormal.A705SupportPrograms.Return

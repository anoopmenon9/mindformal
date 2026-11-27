import MindFormal.Tools.A699Shared.ScalarChange
import MindFormal.Tools.ScalarRestart
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Uniqueness at the physical scalar floor, for an arbitrary nonnegative
entering activity and constant target. The driver is centered by the solver. -/
theorem held_scalar_eq {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (T : ℝ)
    (hs : 0 ≤ start) (x w : C(HorizonTime H, ℝ))
    (hx : ScalarDynamics hH x w (fun t ↦ ν * (T - x.IccExtend hH t)))
    (hx0 : x ⟨0, le_rfl, hH⟩ = start) : x = scalarOU hH ν T start w := by
  have hy := scalarOU_dynamics hH ν T hs w
  ext t
  apply le_antisymm
  · apply scalar_same_innovation_order hH x _ w _ _ hx hy t
      (by rw [hx0, scalarOU_initial _ ν T hs])
    intro s _ h
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h T) ν.coe_nonneg
  · apply scalar_same_innovation_order hH _ x w _ _ hy hx t
      (by rw [hx0, scalarOU_initial _ ν T hs])
    intro s _ h
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h T) ν.coe_nonneg

/-- A change of constant target is exactly a linear change of the driver;
the same minimal regulator and initial state are retained. -/
theorem held_target_shift {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (T S : ℝ)
    (x w v : C(HorizonTime H, ℝ))
    (hx : ScalarDynamics hH x w (fun t ↦ ν * (T - x.IccExtend hH t)))
    (hv : ∀ t, v t - v ⟨0, le_rfl, hH⟩ =
      w t - w ⟨0, le_rfl, hH⟩ + (ν : ℝ) * (T - S) * t) :
    ScalarDynamics hH x v (fun t ↦ ν * (S - x.IccExtend hH t)) := by
  have hc : Continuous (fun t ↦ (ν : ℝ) * (S - x.IccExtend hH t)) := by fun_prop
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  refine ⟨hc.intervalIntegrable _ _, ⟨k, hk0, hkm, hkf, ?_⟩, hx.nonnegative⟩
  intro t
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (T - x.IccExtend hH s)) =
      (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (S - x.IccExtend hH s)) +
        (ν : ℝ) * (T - S) * t := by
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ),
          (ν : ℝ) * (S - x.IccExtend hH s) + (ν : ℝ) * (T - S) := by
        apply intervalIntegral.integral_congr
        intro s _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (intervalIntegrable_const)]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
  rw [hv]
  have he := hke t
  rw [hi] at he
  linarith

theorem held_target_order {H start T S : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (hs : 0 ≤ start) (hTS : T ≤ S) (w : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    scalarOU hH ν T start w t ≤ scalarOU hH ν S start w t := by
  apply scalar_same_innovation_order hH _ _ w _ _
    (scalarOU_dynamics hH ν T hs w) (scalarOU_dynamics hH ν S hs w) t
    (by rw [scalarOU_initial _ ν T hs, scalarOU_initial _ ν S hs])
  intro s _ h
  simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hTS h) ν.coe_nonneg

/-- The actual floor solver is uniformly stable under a centered driver
perturbation. This does not require the reference path to stay off the floor. -/
theorem held_driver_bound {H start δ : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (T : ℝ)
    (hs : 0 ≤ start) (hδ : 0 ≤ δ) (w v : C(HorizonTime H, ℝ))
    (hdriver : ∀ t, |(w t - w ⟨0, le_rfl, hH⟩) -
      (v t - v ⟨0, le_rfl, hH⟩)| ≤ δ) (t : HorizonTime H) :
    |scalarOU hH ν T start w t - scalarOU hH ν T start v t| ≤ 2 * δ := by
  have hd (a b : C(HorizonTime H, ℝ))
      (hab : ∀ t, |(a t - a ⟨0, le_rfl, hH⟩) -
        (b t - b ⟨0, le_rfl, hH⟩)| ≤ δ) :
      scalarOU hH ν T start a t - scalarOU hH ν T start b t ≤ 2 * δ := by
    apply scalar_dissipative_comparison hH _ _ a b _ _
      (scalarOU_dynamics hH ν T hs a) (scalarOU_dynamics hH ν T hs b) t hδ
      (by rw [scalarOU_initial _ ν T hs, scalarOU_initial _ ν T hs, sub_self]; exact hδ)
      (fun s _ ↦ hab s)
    intro s _ h
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h T) ν.coe_nonneg
  have ha := hd w v hdriver
  have hb := hd v w (fun s ↦ by simpa only [abs_sub_comm] using hdriver s)
  rw [abs_le]
  constructor <;> linarith

/-- A continuous nonnegative control trajectory is realized by its
computed additive driver, with zero regulator. This is used to construct
strict passage events, never as a supplied successful stochastic path. -/
def trajectoryDriver (ν : ℝ≥0) (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t - f 0 - ∫ s in (0 : ℝ)..t, (ν : ℝ) * (T - f s)

theorem trajectoryDriver_continuous (ν : ℝ≥0) (T : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) : Continuous (trajectoryDriver ν T f) := by
  have hc : Continuous (fun s ↦ (ν : ℝ) * (T - f s)) := by fun_prop
  exact (hf.sub continuous_const).sub (continuous_iff_continuousAt.mpr
    fun t ↦ (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)

theorem trajectoryDriver_zero (ν : ℝ≥0) (T : ℝ) (f : ℝ → ℝ) :
    trajectoryDriver ν T f 0 = 0 := by simp [trajectoryDriver]

def trajectoryPath {H : ℝ} (f : ℝ → ℝ) (hf : Continuous f) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ f t, hf.comp continuous_subtype_val⟩

theorem trajectory_dynamics {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (T : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ t ∈ Icc 0 H, 0 ≤ f t) :
    ScalarDynamics hH (trajectoryPath f hf)
      (trajectoryPath (trajectoryDriver ν T f) (trajectoryDriver_continuous ν T hf))
      (fun t ↦ ν * (T - (trajectoryPath f hf).IccExtend hH t)) := by
  have hc : Continuous (fun t ↦ (ν : ℝ) * (T - (trajectoryPath f hf).IccExtend hH t)) := by
    fun_prop
  refine ⟨hc.intervalIntegrable _ _, ⟨0, rfl, fun _ _ _ ↦ le_rfl,
    fun _ _ _ _ ↦ rfl, ?_⟩, fun t ↦ hpos t t.property⟩
  intro t
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) *
      (T - (trajectoryPath f hf).IccExtend hH s)) =
      ∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (T - f s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    change (ν : ℝ) * (T - Set.IccExtend hH (trajectoryPath f hf) s) = _
    rw [Set.IccExtend_of_mem _ _
      (show s ∈ Icc 0 H from ⟨hs.1, hs.2.trans t.property.2⟩)]
    rfl
  change f t = f 0 + _ + (trajectoryDriver ν T f t - trajectoryDriver ν T f 0) + 0
  rw [hi, trajectoryDriver_zero]
  dsimp [trajectoryDriver]
  ring

def targetResponse (ν : ℝ≥0) (d t : ℝ) : ℝ := d * (1 - Real.exp (-(ν : ℝ) * t))

theorem targetResponse_continuous (ν : ℝ≥0) (d : ℝ) : Continuous (targetResponse ν d) := by
  unfold targetResponse
  fun_prop

theorem targetResponse_zero (ν : ℝ≥0) (d : ℝ) : targetResponse ν d 0 = 0 := by
  simp [targetResponse]

theorem targetResponse_integral (ν : ℝ≥0) (d t : ℝ) :
    (∫ s in (0 : ℝ)..t, (ν : ℝ) * (d - targetResponse ν d s)) = targetResponse ν d t := by
  have hd (s : ℝ) : HasDerivAt (targetResponse ν d)
      ((ν : ℝ) * (d - targetResponse ν d s)) s := by
    convert (((hasDerivAt_id s).const_mul (-(ν : ℝ))).exp.const_sub 1).const_mul d using 1
    · rfl
    · dsimp [targetResponse]
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((continuous_const.mul (continuous_const.sub
      (targetResponse_continuous ν d))).intervalIntegrable 0 t)
  simpa only [targetResponse_zero, sub_zero] using hi

theorem trajectoryDriver_targetResponse (ν : ℝ≥0) (T d : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    trajectoryDriver ν (T + d) (fun t ↦ f t + targetResponse ν d t) =
      trajectoryDriver ν T f := by
  funext t
  have hi : (∫ s in (0 : ℝ)..t, (ν : ℝ) *
      (T + d - (f s + targetResponse ν d s))) =
      (∫ s in (0 : ℝ)..t, (ν : ℝ) * (T - f s)) + targetResponse ν d t := by
    calc
      _ = ∫ s in (0 : ℝ)..t, (ν : ℝ) * (T - f s) +
          (ν : ℝ) * (d - targetResponse ν d s) := by
        apply intervalIntegral.integral_congr
        intro s _
        ring
      _ = _ := by
        have h1 : Continuous (fun s ↦ (ν : ℝ) * (T - f s)) := by fun_prop
        have h2 : Continuous (fun s ↦ (ν : ℝ) * (d - targetResponse ν d s)) :=
          continuous_const.mul (continuous_const.sub (targetResponse_continuous ν d))
        rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
          targetResponse_integral]
  dsimp only [trajectoryDriver]
  rw [hi, targetResponse_zero]
  ring

end
end MindFormal.A699Shared

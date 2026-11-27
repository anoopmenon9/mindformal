import MindFormal.Tools.CalibrationTransfer.LinearTube
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory Set

/-- The printed coordinate constants: one for free motion, two for either
single face and four for an interval. -/
def reflectionFactor (lo hi : Option ℝ) : ℝ :=
  if lo = none ∧ hi = none then 1 else if lo.isSome ∧ hi.isSome then 4 else 2

theorem reflectionFactor_nonneg (lo hi : Option ℝ) : 0 ≤ reflectionFactor lo hi := by
  unfold reflectionFactor
  split_ifs <;> norm_num

def NormalDynamics.constant {H : ℝ} (hH : 0 ≤ H) (lo hi : Option ℝ) (z : ℝ)
    (hl : ∀ a, lo = some a → a ≤ z) (hu : ∀ a, hi = some a → z ≤ a) :
    NormalDynamics hH lo hi (ContinuousMap.const _ z) 0 (fun _ ↦ 0) where
  lower := 0
  upper := 0
  lower_mono := monotone_const
  upper_mono := monotone_const
  lower_bound := fun a h _ ↦ hl a h
  upper_bound := fun a h _ ↦ hu a h
  lower_absent := fun _ ↦ rfl
  upper_absent := fun _ ↦ rfl
  lower_flat := fun _ _ _ _ _ _ ↦ rfl
  upper_flat := fun _ _ _ _ _ _ ↦ rfl
  integrable := intervalIntegrable_const
  equation := fun _ ↦ by simp

/-- Comparing a normal writer with its own admissible constant start pays
both regulators. This bound is used before the first state-box exit. -/
theorem normal_displacement {H F b : ℝ} (hH : 0 ≤ H)
    {lo hi : Option ℝ} {x w : C(HorizonTime H, ℝ)} {f : ℝ → ℝ}
    (hx : NormalDynamics hH lo hi x w f) (hF : 0 ≤ F) (hb : 0 ≤ b)
    (t : HorizonTime H) (hf : ∀ s : HorizonTime H, s ≤ t → |f s| ≤ F)
    (hw : ∀ s, s ≤ t → |w s - w ⟨0, le_rfl, hH⟩| ≤ b) :
    |x t - x ⟨0, le_rfl, hH⟩| ≤ reflectionFactor lo hi * ((t : ℝ) * F + b) := by
  let z := x ⟨0, le_rfl, hH⟩
  let y : C(HorizonTime H, ℝ) := ContinuousMap.const _ z
  let hy := NormalDynamics.constant hH lo hi z
    (fun a ha ↦ hx.lower_bound a ha _) (fun a ha ↦ hx.upper_bound a ha _)
  let B : C(HorizonTime H, ℝ) := ⟨fun s ↦ F * s, by fun_prop⟩
  have hBe : ∀ s, B s = B ⟨0, le_rfl, hH⟩ + ∫ r in (0 : ℝ)..(s : ℝ), F := by
    intro s
    simp only [B, ContinuousMap.coe_mk, mul_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, zero_add]
    ring
  have hBnn : ∀ s, 0 ≤ B s := fun s ↦ mul_nonneg hF s.property.1
  have hup := reflected_barrier hH x y w 0 (hx.lower - hx.upper) 0 B f (fun _ ↦ 0)
    (fun _ ↦ F) hx.integrable intervalIntegrable_const intervalIntegrable_const
    hx.equation (by intro s; simp [y]) hBe hBnn
    (by simpa only [hy, NormalDynamics.constant, sub_self] using hx.restoring hy) hb
    (by simp [y, z, B]) t
    (by simpa only [ContinuousMap.zero_apply, sub_self, sub_zero] using hw)
    (by intro s hs _; simpa only [zero_add] using (abs_le.mp (hf s hs)).2)
  have hlo := reflected_barrier hH y x 0 w 0 (hx.lower - hx.upper) B (fun _ ↦ 0) f
    (fun _ ↦ F) intervalIntegrable_const hx.integrable intervalIntegrable_const
    (by intro s; simp [y]) hx.equation hBe hBnn
    (by simpa only [hy, NormalDynamics.constant, sub_self] using hy.restoring hx) hb
    (by simp [y, z, B]) t
    (by simpa only [ContinuousMap.zero_apply, sub_self, zero_sub, abs_neg] using hw)
    (by intro s hs _; linarith [(abs_le.mp (hf s hs)).1])
  have hstrong : |x t - z| ≤ (t : ℝ) * F + 2 * b := by
    change x t - z ≤ F * t + 2 * b at hup
    change z - x t ≤ F * t + 2 * b at hlo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hn : lo = none ∧ hi = none
  · have he := hx.equation t
    rw [hx.lower_absent hn.1, hx.upper_absent hn.2] at he
    simp only [ContinuousMap.zero_apply, sub_self, add_zero] at he
    have hi : |∫ s in (0 : ℝ)..(t : ℝ), f s| ≤ (t : ℝ) * F := by
      have hfi := hx.integrable.mono_set (by
        rw [uIcc_of_le t.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl t.property.2)
      calc
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), |f s| :=
          intervalIntegral.abs_integral_le_integral_abs t.property.1
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), F := by
          apply intervalIntegral.integral_mono_on t.property.1 hfi.abs intervalIntegrable_const
          intro s hs
          exact hf ⟨s, hs.1, hs.2.trans t.property.2⟩ hs.2
        _ = _ := by simp
    have he' : x t - z = (∫ s in (0 : ℝ)..(t : ℝ), f s) +
        (w t - w ⟨0, le_rfl, hH⟩) := by dsimp [z]; linarith only [he]
    rw [he', reflectionFactor, ite_eq_left hn, one_mul]
    exact (abs_add_le _ _).trans (add_le_add hi (hw t le_rfl))
  · unfold reflectionFactor
    rw [ite_eq_right hn]
    split_ifs <;> nlinarith [mul_nonneg t.property.1 hF]

/-- A normal upper push can only help the activity upper envelope; a
lower push is flat on an excursion above the start/target maximum. -/
theorem normal_activity_upper {H M b : ℝ} (hH : 0 ≤ H)
    {lo hi : Option ℝ} {x w : C(HorizonTime H, ℝ)} {f : ℝ → ℝ}
    (hx : NormalDynamics hH lo hi x w f) (hb : 0 ≤ b)
    (hstart : x ⟨0, le_rfl, hH⟩ ≤ M) (t : HorizonTime H)
    (hw : ∀ s, s ≤ t → |w s - w ⟨0, le_rfl, hH⟩| ≤ b)
    (hf : ∀ s : HorizonTime H, s ≤ t → M ≤ x s → f s ≤ 0) :
    x t ≤ M + 2 * b := by
  let y : C(HorizonTime H, ℝ) := ContinuousMap.const _ M
  have hr : Restoring x y (hx.lower - hx.upper) 0 := by
    have hh := restoring_of_normal x y hx.lower hx.upper 0 0 hx.upper_mono monotone_const
      (by
        intro s r hsr hxy
        rcases Option.eq_none_or_eq_some lo with hl | ⟨a, hl⟩
        · simp only [hx.lower_absent hl, ContinuousMap.zero_apply]
        · apply hx.lower_flat a hl s r hsr
          intro u hu
          have ha := hx.lower_bound a hl ⟨0, le_rfl, hH⟩
          have hxu := hxy u hu
          change M < x u at hxu
          linarith) (by intros; rfl)
    simpa only [sub_self] using hh
  have h := reflected_barrier hH x y w 0 (hx.lower - hx.upper) 0 0 f (fun _ ↦ 0)
    (fun _ ↦ 0) hx.integrable intervalIntegrable_const intervalIntegrable_const hx.equation
    (by intro s; simp [y]) (by intro s; simp) (by intro s; simp) hr hb
    (by change x _ - M ≤ 0; linarith) t
    (by simpa only [ContinuousMap.zero_apply, sub_self, sub_zero] using hw)
    (by intro s hs hxM; simpa using hf s hs (by simpa [y] using hxM))
  change x t - M ≤ 0 + 2 * b at h
  linarith

end
end MindFormal.CalibrationTransfer

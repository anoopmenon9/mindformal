import MindFormal.Tools.A699Shared.MovingScalar
import MindFormal.Tools.A699Shared.GlobalScalar
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A lower drift bound controls every increment of the reflected scalar
equation. The minimal regulator is retained and its increasing increment
can only improve this lower bound. -/
theorem scalar_increment_lower {H : ℝ} (hH : 0 ≤ H)
    (x w : C(HorizonTime H, ℝ)) (f : ℝ → ℝ) (hx : ScalarDynamics hH x w f)
    (a b : HorizonTime H) (hab : a ≤ b) (K : ℝ)
    (hf : ∀ s ∈ Icc (a : ℝ) (b : ℝ), -K ≤ f s) :
    x a - K * ((b : ℝ) - a) + (w b - w a) ≤ x b := by
  have hfa : IntervalIntegrable f volume 0 (a : ℝ) := hx.integrable.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le a.property.1]
    exact Icc_subset_Icc le_rfl a.property.2)
  have hfab : IntervalIntegrable f volume (a : ℝ) (b : ℝ) := hx.integrable.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le (show (a : ℝ) ≤ b from hab)]
    exact Icc_subset_Icc a.property.1 b.property.2)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ -K) volume (a : ℝ) b)
    hfab hf
  rw [intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have he := intervalIntegral.integral_add_adjacent_intervals hfa hfab
  obtain ⟨k, _, hkm, _, hke⟩ := hx.regulator
  have ha := hke a
  have hb := hke b
  have hk := hkm hab
  nlinarith

/-- Every nonnegative-target scalar activity has a finite uniform lower
drift bound on a compact interval, derived from the continuous path itself.
No upper regularity or upper bound on the target is needed. -/
theorem scalar_nonnegative_target_increments {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hx : ScalarDynamics hH x w (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hT : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ T s) :
    ∃ K : ℝ, ∀ a b : HorizonTime H, a ≤ b →
      x a - K * ((b : ℝ) - a) + (w b - w a) ≤ x b := by
  let z : HorizonTime H := ⟨0, le_rfl, hH⟩
  obtain ⟨r, _, hr⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (HorizonTime H)).Nonempty from ⟨z, mem_univ z⟩)
    x.continuous.continuousOn
  refine ⟨ν * x r, fun a b hab ↦ scalar_increment_lower hH x w _ hx a b hab _ ?_⟩
  intro s hs
  let u : HorizonTime H := ⟨s, a.property.1.trans hs.1, hs.2.trans b.property.2⟩
  have hmax : x u ≤ x r := hr (mem_univ u)
  have ht := hT s u.property
  rw [show x.IccExtend hH s = x u from Set.IccExtend_val hH x u]
  nlinarith [mul_nonneg ν.coe_nonneg ht,
    mul_nonneg ν.coe_nonneg (sub_nonneg.mpr hmax)]

theorem scalar_nnreal_increments (H : ℝ≥0) (ν : ℝ≥0)
    (X W T : ℝ≥0 → ℝ) (hX : Continuous X) (hW : Continuous W)
    (hx : ScalarDynamics H.coe_nonneg (restrictScalar H X hX) (restrictScalar H W hW)
      (fun s ↦ ν * (T s.toNNReal - X s.toNNReal)))
    (hT : ∀ s ≤ H, 0 ≤ T s) :
    ∃ K : ℝ, ∀ a b : ℝ≥0, a ≤ b → b ≤ H →
      X a - K * ((b : ℝ) - a) + (W b - W a) ≤ X b := by
  have hx' : ScalarDynamics H.coe_nonneg (restrictScalar H X hX) (restrictScalar H W hW)
      (fun s ↦ ν * (T s.toNNReal - (restrictScalar H X hX).IccExtend H.coe_nonneg s)) := by
    apply hx.congr_forcing
    intro s hs
    dsimp only
    rw [ContinuousMap.coe_IccExtend,
      Set.IccExtend_of_mem H.coe_nonneg _ ⟨hs.1.le, hs.2.le⟩]
    rfl
  obtain ⟨K, hK⟩ := scalar_nonnegative_target_increments H.coe_nonneg ν _ _
    (fun s ↦ T s.toNNReal) hx' (fun s hs ↦ hT _
      (Real.toNNReal_le_iff_le_coe.mpr hs.2))
  refine ⟨K, fun a b hab hb ↦ ?_⟩
  simpa only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe] using
    hK ⟨a, a.coe_nonneg, hab.trans hb⟩ ⟨b, b.coe_nonneg, hb⟩ hab

end
end MindFormal.A699Shared

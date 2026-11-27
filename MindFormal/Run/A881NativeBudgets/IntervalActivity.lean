import MindFormal.Tools.A881NativeBudgets.Convolution
import MindFormal.Run.CompanionBounds.ReflectedBudgets

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- All cuts share the same full-horizon null set. This is the proved shift of
the original scalar equation, with the original innovation path, not a new run. -/
theorem native_interval_geometry (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ, ∀ hs : s ∈ Icc (0 : ℝ) H,
      ∃ x ξ : C(HorizonTime ((H : ℝ) - s), ℝ),
        (∀ u, x u = activityPath E a i ω (s + u)) ∧
        (∀ u, ξ u = innovationPath E a i ω (s + u)) ∧
        IntervalIntegrable (fun u ↦ targetPath E a i ω (s + u)) volume 0 ((H : ℝ) - s) ∧
        ScalarDynamics (sub_nonneg.mpr hs.2) x ξ
          (fun u ↦ (E.observed.member a).activity.ν *
            (targetPath E a i ω (s + u) - x.IccExtend (sub_nonneg.mpr hs.2) u)) := by
  filter_upwards [A641Awareness.native_activity E a H i hlo hup] with ω hω s hs
  obtain ⟨x, ξ, f, hx, hξ, hf, hd, _⟩ := hω
  have hnn (u : HorizonTime (H : ℝ)) :
      (u : ℝ).toNNReal = (⟨u, u.property.1⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal _ u.property.1
  have hxa (u : HorizonTime (H : ℝ)) : x u = activityPath E a i ω u := by
    simpa only [activityPath, hnn] using hx u
  have hξa (u : HorizonTime (H : ℝ)) : ξ u = innovationPath E a i ω u := by
    simpa only [innovationPath, hnn] using hξ u
  have hfa (u : HorizonTime (H : ℝ)) :
      f u = (E.observed.member a).activity.ν * (targetPath E a i ω u - x u) := by
    simpa only [targetPath, hnn] using hf u
  have hT := A641Awareness.scalar_target_integrable H.coe_nonneg x ξ
    (targetPath E a i ω) f hd (E.observed.member a).activity.ν_pos.ne' hfa
  have hTs : IntervalIntegrable (targetPath E a i ω) volume s H :=
    hT.mono_set (by
      rw [uIcc_of_le hs.2, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc hs.1 le_rfl)
  let c : HorizonTime (H : ℝ) := ⟨s, hs⟩
  refine ⟨shiftPath c x, shiftPath c ξ, ?_, ?_, ?_, ?_⟩
  · intro u
    exact hxa (shiftTime c u)
  · intro u
    exact hξa (shiftTime c u)
  · simpa using hTs.comp_add_left s
  · apply (hd.shift c).congr_forcing
    intro u hu
    let v : HorizonTime ((H : ℝ) - s) := ⟨u, hu.1.le, hu.2.le⟩
    have hh := hfa (shiftTime c v)
    change f (s + u) = (E.observed.member a).activity.ν *
      (targetPath E a i ω (s + u) - Set.IccExtend (sub_nonneg.mpr hs.2) (shiftPath c x) u)
    rw [Set.IccExtend_of_mem _ _ ⟨hu.1.le, hu.2.le⟩]
    exact hh

/-- Sharp tracking on every original interval. The budget uses literal
innovation increments from its left endpoint; switching reference targets are
allowed. No target bound or noise budget after t is imposed. -/
theorem native_interval_tracking (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
      ∀ (R : ℝ → ℝ) (y₀ e₀ dT b : ℝ),
        IntervalIntegrable R volume s H → 0 ≤ b →
        |activityPath E a i ω s - y₀| ≤ e₀ →
        (∀ u ∈ Icc s t, |targetPath E a i ω u - R u| ≤ dT) →
        (∀ u ∈ Icc s t, |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
        |activityPath E a i ω t -
          expConv (E.observed.member a).activity.ν y₀ (fun u ↦ R (s + u)) (t - s)| ≤
          e₀ * Real.exp (-(E.observed.member a).activity.ν * (t - s)) +
          dT * (1 - Real.exp (-(E.observed.member a).activity.ν * (t - s))) + 4 * b := by
  filter_upwards [native_interval_geometry E a i H hlo hup]
    with ω hω s t hs hst ht R y₀ e₀ dT b hR hb he htarget hnoise
  obtain ⟨x, ξ, hx, hξ, hT, hd⟩ := hω s ⟨hs, hst.trans ht⟩
  let v : HorizonTime ((H : ℝ) - s) := ⟨t - s, sub_nonneg.mpr hst, by linarith⟩
  have hR' : IntervalIntegrable (fun u ↦ R (s + u)) volume 0 ((H : ℝ) - s) := by
    simpa using hR.comp_add_left s
  have hh := scalar_sharp_tracking (sub_nonneg.mpr (hst.trans ht))
    (E.observed.member a).activity.ν_pos x ξ
    (fun u ↦ targetPath E a i ω (s + u)) (fun u ↦ R (s + u)) hT
    (fun _ _ ↦ le_max_right _ _) hR' hd hb v (by simpa only [hx, add_zero] using he)
    (by intro u hu; exact htarget (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (by
      intro u hu
      rw [hξ, hξ, add_zero]
      exact hnoise (s + u) ⟨by linarith [u.property.1], by
        have huv : (u : ℝ) ≤ t - s := hu
        linarith⟩)
  simpa only [hx, v, show s + (t - s) = t by ring] using hh

/-- An independent one-sided lower envelope on an arbitrary interval of the
same experiment. The complete actual target, including all competitors, is used. -/
theorem native_interval_lower (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
      ∀ L b : ℝ, 0 ≤ b →
        (∀ u ∈ Icc s t, L ≤ targetPath E a i ω u) →
        (∀ u ∈ Icc s t, |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
        Real.exp (-(E.observed.member a).activity.ν * (t - s)) * activityPath E a i ω s +
          L * (1 - Real.exp (-(E.observed.member a).activity.ν * (t - s))) - 4 * b ≤
          activityPath E a i ω t := by
  filter_upwards [native_interval_geometry E a i H hlo hup]
    with ω hω s t hs hst ht L b hb htarget hnoise
  obtain ⟨x, ξ, hx, hξ, hT, hd⟩ := hω s ⟨hs, hst.trans ht⟩
  let v : HorizonTime ((H : ℝ) - s) := ⟨t - s, sub_nonneg.mpr hst, by linarith⟩
  have hh := scalar_lower_envelope (sub_nonneg.mpr (hst.trans ht))
    (E.observed.member a).activity.ν_pos x ξ
    (fun u ↦ targetPath E a i ω (s + u)) hT (fun _ _ ↦ le_max_right _ _) hd hb v
    (by intro u hu; exact htarget (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (by
      intro u hu
      rw [hξ, hξ, add_zero]
      exact hnoise (s + u) ⟨by linarith [u.property.1], by
        have huv : (u : ℝ) ≤ t - s := hu
        linarith⟩)
  simpa only [hx, add_zero, v, show s + (t - s) = t by ring] using hh

/-- The upper envelope independently needs only the full target's upper bound. -/
theorem native_interval_upper (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
      ∀ U b : ℝ, 0 ≤ b →
        (∀ u ∈ Icc s t, targetPath E a i ω u ≤ U) →
        (∀ u ∈ Icc s t, |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
        activityPath E a i ω t ≤
          Real.exp (-(E.observed.member a).activity.ν * (t - s)) * activityPath E a i ω s +
          U * (1 - Real.exp (-(E.observed.member a).activity.ν * (t - s))) + 4 * b := by
  filter_upwards [native_interval_geometry E a i H hlo hup]
    with ω hω s t hs hst ht U b hb htarget hnoise
  obtain ⟨x, ξ, hx, hξ, hT, hd⟩ := hω s ⟨hs, hst.trans ht⟩
  let v : HorizonTime ((H : ℝ) - s) := ⟨t - s, sub_nonneg.mpr hst, by linarith⟩
  have hh := scalar_upper_envelope (sub_nonneg.mpr (hst.trans ht))
    (E.observed.member a).activity.ν_pos x ξ
    (fun u ↦ targetPath E a i ω (s + u)) hT (fun _ _ ↦ le_max_right _ _) hd hb v
    (by intro u hu; exact htarget (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (by
      intro u hu
      rw [hξ, hξ, add_zero]
      exact hnoise (s + u) ⟨by linarith [u.property.1], by
        have huv : (u : ℝ) ≤ t - s := hu
        linarith⟩)
  simpa only [hx, add_zero, v, show s + (t - s) = t by ring] using hh

end
end MindFormal.A881NativeBudgets

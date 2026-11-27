/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.ActivityEnclosure

/-! Constant reference targets are comparison calculations, while the
error is proved from the complete evolving native target and original noise. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_reference_error (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ K z e₀ dT b : ℝ, 0 ≤ K → 0 ≤ e₀ → 0 ≤ dT → 0 ≤ b →
      |mindActivity (E.observed.path a 0 ω) i - z| ≤ e₀ →
      (∀ s ∈ Icc (0 : ℝ) H,
        |GivenCompleteHistory.target E.observed a s.toNNReal ω i - K| ≤ dT) →
      (∀ s ∈ Icc (0 : ℝ) H,
        |CountableScopeRepair.CompleteProjection.coordinateInnovation E a
          (.inr (.inl i)) s.toNNReal ω| ≤ b) →
      ∀ t ∈ Icc (0 : ℝ) H,
        |mindActivity (E.observed.path a t.toNNReal ω) i -
          referenceActivity (E.observed.member a).activity.ν K z t| ≤ e₀ + 4 * b + dT := by
  filter_upwards [native_activity_enclosure E a i H hlo hup]
    with ω hA K z e₀ dT b hK he hd hb hstart htarget hnoise t ht
  have hnn (s : HorizonTime (H : ℝ)) :
      (s : ℝ).toNNReal = (⟨s, s.property.1⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal _ s.property.1
  have hh := hA (max (K - dT) 0) (K + dT) b (le_max_right _ _) (by positivity) hb
    ⟨t, ht⟩ (by
      intro s hs
      have hx := (abs_le.mp (htarget s s.property))
      constructor
      · rw [max_le_iff]
        constructor
        · simpa only [hnn] using (show K - dT ≤
            GivenCompleteHistory.target E.observed a (s : ℝ).toNNReal ω i by linarith)
        · exact le_max_right _ _
      · simpa only [hnn] using (show
          GivenCompleteHistory.target E.observed a (s : ℝ).toNNReal ω i ≤ K + dT by linarith))
    (by intro s hs; simpa only [hnn] using hnoise s s.property)
  have htn : t.toNNReal = (⟨t, ht.1⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal _ ht.1
  rw [← htn] at hh
  have hE0 : 0 ≤ Real.exp (-(E.observed.member a).activity.ν * t) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(E.observed.member a).activity.ν * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hν := (E.observed.member a).activity.ν_pos
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) ht.1
  have hmax : K - dT ≤ max (K - dT) 0 := le_max_left _ _
  have hstart' := abs_le.mp hstart
  have hlow : referenceActivity (E.observed.member a).activity.ν K z t - (e₀ + dT) ≤
      referenceActivity (E.observed.member a).activity.ν (max (K - dT) 0)
        (mindActivity (E.observed.path a 0 ω) i) t := by
    dsimp [referenceActivity]
    nlinarith [mul_nonneg (sub_nonneg.mpr hE1)
      (sub_nonneg.mpr hmax), mul_nonneg hE0 (sub_nonneg.mpr hstart'.1),
      mul_nonneg (sub_nonneg.mpr hE1) he]
  have hhigh : referenceActivity (E.observed.member a).activity.ν (K + dT)
        (mindActivity (E.observed.path a 0 ω) i) t ≤
      referenceActivity (E.observed.member a).activity.ν K z t + (e₀ + dT) := by
    dsimp [referenceActivity]
    nlinarith [mul_nonneg hE0 (sub_nonneg.mpr hstart'.2),
      mul_nonneg (sub_nonneg.mpr hE1) he, mul_nonneg hE0 hd]
  exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩

end
end MindFormal.CompanionAttention

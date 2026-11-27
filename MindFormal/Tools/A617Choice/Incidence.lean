import Mathlib

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

theorem finite_event_coefficient {t : ℝ} (ht : 0 ≤ t) (weight event : ℝ → ℝ)
    (hw : IntervalIntegrable weight volume 0 t)
    (hwe : IntervalIntegrable (fun s ↦ weight s * event s) volume 0 t)
    (hw0 : ∀ s ∈ Icc 0 t, 0 ≤ weight s)
    (he : ∀ s ∈ Icc 0 t, event s ∈ Icc (0 : ℝ) 1)
    (hden : 0 < ∫ s in 0..t, weight s) :
    (∫ s in 0..t, weight s * event s) / (∫ s in 0..t, weight s) ∈ Icc (0 : ℝ) 1 ∧
    (∀ d₀ d₁ : ℝ,
      (∫ s in 0..t, weight s * (d₀ + d₁ * event s)) =
        (∫ s in 0..t, weight s) *
          (d₀ + d₁ * ((∫ s in 0..t, weight s * event s) / (∫ s in 0..t, weight s)))) := by
  have hn : 0 ≤ ∫ s in 0..t, weight s * event s := by
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact mul_nonneg (hw0 s hs) (he s hs).1
  have hu : (∫ s in 0..t, weight s * event s) ≤ ∫ s in 0..t, weight s := by
    apply intervalIntegral.integral_mono_on ht hwe hw
    intro s hs
    exact mul_le_of_le_one_right (hw0 s hs) (he s hs).2
  refine ⟨⟨div_nonneg hn hden.le, (div_le_one hden).mpr hu⟩, ?_⟩
  intro d₀ d₁
  have hs : (fun s ↦ weight s * (d₀ + d₁ * event s)) =
      fun s ↦ weight s * d₀ + (weight s * event s) * d₁ := by funext s; ring
  rw [hs, intervalIntegral.integral_add (hw.mul_const d₀) (hwe.mul_const d₁),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  field_simp [hden.ne']

theorem absent_event_integral (weight event : ℝ → ℝ) (t : ℝ)
    (ha : ∀ s ∈ uIcc 0 t, event s = 0) :
    (∫ s in 0..t, weight s * event s) = 0 := by
  calc
    _ = ∫ s in 0..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [ha s hs, mul_zero]
    _ = 0 := intervalIntegral.integral_zero

/-- Explicit independence is used exactly once, in the intersection
product. Nothing here asserts it for native adaptive sampling. -/
theorem independent_nonevent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (m : ℕ) (X : Fin m → Ω → Bool)
    (hind : iIndepFun X μ) (hX : ∀ j, Measurable (X j)) (p : ℝ)
    (hp : ∀ j, μ.real {ω | X j ω = true} = p) :
    μ.real {ω | ∀ j, X j ω = false} = (1 - p) ^ m := by
  have he := hind.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ ↦ {false}) (fun _ _ ↦ measurableSet_singleton _)
  have hf (j : Fin m) : μ.real (X j ⁻¹' {false}) = 1 - p := by
    have hs : X j ⁻¹' {false} = {ω | X j ω = true}ᶜ := by
      ext ω
      cases X j ω <;> simp
    rw [hs, measureReal_compl (measurableSet_eq_fun (hX j) measurable_const), hp j]
    simp
  have hs : (⋂ j ∈ (Finset.univ : Finset (Fin m)), X j ⁻¹' {false}) =
      {ω | ∀ j, X j ω = false} := by ext ω; simp
  rw [hs] at he
  have hr := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_prod, ← measureReal_def, hf, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hr
  exact hr

end
end MindFormal.A617Choice

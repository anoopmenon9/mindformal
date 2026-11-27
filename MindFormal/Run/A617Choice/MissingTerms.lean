import MindFormal.Run.A617Choice.NativeValueIntegral

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Event absence removes precisely its delivery term. This is the actual
localized native identity with the initial bank, baseline, all other
contents and the adapted original-row stochastic integral retained. -/
theorem native_absent_delivery (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (identity : ∀ δ, (E.observed.member a).response δ b = δ b)
    (d₀ d₁ : ℝ) (event : ℝ≥0 → Ω → ℝ)
    (delivery : ∀ t ω, (E.observed.member a).drift.reward (E.observed.input t ω a) b =
      d₀ + d₁ * event t ω) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      (∀ s ∈ uIcc (0 : ℝ) t, event s.toNNReal ω = 0) →
      valueCurve E a i b v ω t =
        Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), valueLoss E a i b v ω s) *
          (valueCurve E a i b v ω 0 +
            (∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (∫ u in (0 : ℝ)..s, valueLoss E a i b v ω u) *
                ((E.observed.member a).η b * presence E a i s.toNNReal ω *
                  (d₀ + otherContent E a i b v s.toNNReal ω))) +
            valueForwardIntegral E a i b v k t ω) := by
  filter_upwards [native_value_integrating_factor E boundary a i b v identity]
    with ω h k t ht absent
  rw [h k t ht]
  have hf : (∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (∫ u in (0 : ℝ)..s, valueLoss E a i b v ω u) * valueForce E a i b v ω s) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (∫ u in (0 : ℝ)..s, valueLoss E a i b v ω u) *
          ((E.observed.member a).η b * presence E a i s.toNNReal ω *
            (d₀ + otherContent E a i b v s.toNNReal ω)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [valueForce, delivery, absent s hs, mul_zero, add_zero]
  rw [hf]

omit [Fintype J] in
/-- A nonzero actual entering bank remains nonzero on a positive interval,
irrespective of the event indicator. Only native path continuity is used. -/
theorem native_prior_persists (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (ω : Ω) (hn : valueCurve E a i b v ω 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → valueCurve E a i b v ω t ≠ 0 := by
  have hc : Continuous (valueCurve E a i b v ω) := by
    change Continuous (fun s : ℝ ↦ E.observed.path a s.toNNReal ω
      (.inr (.inr (.inl (i, b, v)))))
    exact (continuous_apply _).comp ((E.observed.continuous a ω).comp continuous_real_toNNReal)
  have he : ∀ᶠ t in nhds (0 : ℝ), valueCurve E a i b v ω t ≠ 0 :=
    hc.continuousAt.eventually_ne hn
  obtain ⟨δ, hd, hb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hd, fun t ht ↦ hb ?_⟩
  simpa only [Real.dist_eq, sub_zero] using ht

end
end MindFormal.A617Choice

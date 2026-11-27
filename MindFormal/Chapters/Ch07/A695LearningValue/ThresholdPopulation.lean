import MindFormal.Run.A695LearningValue.ThresholdPopulation
import MindFormal.Tools.A695LearningValue.ThresholdAverage
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- RC8.13. The declared W,x,r reference, its jumps and full residual,
both writers and finite original loading bounds are supplied coefficient
conditions. The actual event, box closure, maxima comparison and fixed
threshold-population probability are conclusions. The actual CDF retains
atoms and clipped endpoints. Zero duration uses initial error alone. -/
@[clause "12.28" 9]
theorem result_12_28_9_L698
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H start : ℝ≥0) (hs : start ≤ H) (i : Fin (N a))
    (y : HorizonTime H → RecallCoordinate (Fin (N a)) (Λ a) → ℝ)
    (C : ∀ θ, RecallNominal (E θ) a H y)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {m δ ε : ℝ}
    (maximum : (∀ t : HorizonTime H, start ≤ horizonNNReal t → y t (.inr (.inl i)) ≤ m) ∧
      ∃ t : HorizonTime H, start ≤ horizonNNReal t ∧ y t (.inr (.inl i)) = m)
    (error : ∀ θ, (C θ).error ≤ δ) (failure : ∀ θ, (C θ).failure ≤ ε)
    (hp : Integrable (fun θ ↦ μ.real (recallProbe (E θ) a i start H θ)) ρ) :
    (∀ θ, ∃ good : Set Ω, MeasurableSet good ∧ 1 - (C θ).failure ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖(fun k ↦ (E θ).observed.path a (horizonNNReal t) ω (recallIndex k)) - y t‖ ≤ δ) ∧
    (max 0 (ρ.real (Iic (m - δ)) - ε) ≤
      (∫ θ, μ.real (recallProbe (E θ) a i start H θ) ∂ρ) ∧
      (∫ θ, μ.real (recallProbe (E θ) a i start H θ) ∂ρ) ≤
        min 1 (ρ.real (Iic (m + δ)) + ε)) ∧
    (∀ θ, 0 < H → (C θ).failure = min 1
      (2 * ∑ k ∈ Finset.univ.filter (fun k ↦ (C θ).G k ≠ 0),
        Real.exp (-(C θ).b k ^ 2 / (2 * (C θ).G k ^ 2 * (H : ℝ))))) ∧
    (∀ (F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
      (a : A) (i : Fin (N a)) (m δ θ : ℝ),
      (∀ ω, |mindActivity (F.observed.path a 0 ω) i - m| ≤ δ) →
      (if θ ≤ m - δ then (1 : ℝ) else 0) ≤ μ.real (recallProbe F a i 0 0 θ) ∧
        μ.real (recallProbe F a i 0 0 θ) ≤ (if θ ≤ m + δ then (1 : ℝ) else 0)) := by
  refine ⟨?_, ?_, fun θ hH ↦ (C θ).bill hH, fun F a i m δ θ hi ↦ zero_probe_band F a i hi⟩
  · intro θ
    obtain ⟨good, hm, hp, hg⟩ := (C θ).native
    exact ⟨good, hm, hp, fun ω hω t ↦ (hg ω hω t).trans (error θ)⟩
  · exact threshold_average ρ _ hp
      (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      (fun θ ↦ ((C θ).probe_band i start hs maximum (error θ) (failure θ)).1)
      (fun θ ↦ ((C θ).probe_band i start hs maximum (error θ) (failure θ)).2)

end
end MindFormal.A695LearningValue

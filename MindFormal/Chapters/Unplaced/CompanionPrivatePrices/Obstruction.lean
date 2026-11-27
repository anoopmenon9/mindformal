import MindTag
import MindFormal.Run.CompanionPrivatePrices.AcceptedPriceChannel

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal ENNReal

/-- 18.17.3, L873. The declared COMPLETE allowed price-only channel has
equal laws at two different pooled implications. No functional of that law
recovers both targets; no single-record rule is almost surely correct in both
conditions either. The sharp equal-prior bound and near-equal IM4.2 bound are included,
with integrability only for real expectations. This universal record statement
also covers timed price sequences and security-marked records; public bids,
later dividends and private probes belong to a different instrument if allowed.
The first conjunct binds the obstruction to actual positive-acceptance native
PM1/IM1 paid marks, full equations, original noise, zero floor and causal world. -/
@[clause "18.17" 3]
theorem result_18_17_3
    {Ω Θ J : Type*} [mΩ : MeasurableSpace Ω]
    {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (C : AcceptedPriceChannel (Θ := Θ) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    (target : Θ → ℝ) (θ θ' : Θ) (equal : C.law θ = C.law θ')
    (different : target θ ≠ target θ') :
    (¬ Identifies C.law target) ∧
    (∀ {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) [IsProbabilityMeasure P],
      P = Q →
      (¬ ∃ estimate : Z → ℝ, (∀ᵐ z ∂P, estimate z = target θ) ∧
        (∀ᵐ z ∂Q, estimate z = target θ')) ∧
      (∀ estimate : Z → ℝ,
        Integrable (fun z ↦ (estimate z - target θ) ^ 2) P →
        Integrable (fun z ↦ (estimate z - target θ') ^ 2) Q →
        (target θ - target θ') ^ 2 / 4 ≤
          ((∫ z, (estimate z - target θ) ^ 2 ∂P) +
            (∫ z, (estimate z - target θ') ^ 2 ∂Q)) / 2)) ∧
    (∀ {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (eps : ℝ),
      CompanionObservation.recordTV P Q ≤ eps →
      ∀ estimate : Z → ℝ, Measurable estimate → target θ ≤ target θ' →
      Integrable (fun z ↦ (estimate z - target θ) ^ 2) P →
      Integrable (fun z ↦ (estimate z - target θ') ^ 2) Q →
      (target θ - target θ') ^ 2 / 8 * (1 - eps) ≤
        ((∫ z, (estimate z - target θ) ^ 2 ∂P) +
          (∫ z, (estimate z - target θ') ^ 2 ∂Q)) / 2) := by
  refine ⟨C.obstruction target θ θ' equal different, ?_, ?_⟩
  · intro Z _ P Q _ h
    exact ⟨equal_law_no_exact P Q h _ _ different,
      fun estimate ha hb ↦ equal_law_risk P Q h estimate _ _ ha hb⟩
  · intro Z _ P Q _ _ eps close estimate measurable ordered ha hb
    exact near_law_risk P Q eps close estimate measurable _ _ ordered ha hb

end
end MindFormal.CompanionPrivatePrices

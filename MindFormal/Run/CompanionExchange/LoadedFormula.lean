import MindFormal.Run.CompanionExchange.ValueFormula
import MindFormal.Tools.CompanionExchange.ValueLinearity
import MindFormal.Tools.CompanionExchange.CodedBank
import MindFormal.Tools.CompanionExchange.LinearSupport

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory DeterministicBrownianShift.Joint
open scoped NNReal BigOperators

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- For every equal-rate one-content III system with zero delivery and
zero initial values, the integral equations themselves determine the
constant-loading solution. Continuous random C1 presence paths are the
printed subsystem data; the formula is a conclusion. -/
theorem loaded_value_formula (hB : BrownianFiltration μ ℱ B)
    (η τ : ℝ) (H : ℝ≥0) (X : Ω → C1Presence H)
    (Γ : I → J → ℝ) (v : Ω → C(ℝ, I → ℝ))
    (he : ∀ᵐ ω ∂μ, ∀ i, ∀ s ∈ Icc 0 (H : ℝ), v ω s i =
      (∫ u in (0 : ℝ)..s,
        (η * (X ω).val.1 u * ((X ω).val.2 u - (X ω).val.1 u / τ)) * v ω u i) +
          ∑ j, Γ i j * (B j s.toNNReal ω - B j 0 ω)) :
    ∀ᵐ ω ∂μ, (fun i ↦ v ω H i) =
      matrixLoading Γ (codedBank η τ H (X ω).val (sourceBank hB ω)) := by
  have hb : ∀ᵐ ω ∂μ, ∀ j t, continuousSource hB j t ω = B j t ω :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).mk_ae_forall_eq
  filter_upwards [he, hb] with ω he hb
  funext i
  let w : C(ℝ≥0, ℝ) := ∑ j, Γ i j • sourceCode hB j ω
  have hw (s : ℝ) : w s.toNNReal - w 0 =
      ∑ j, Γ i j * (B j s.toNNReal ω - B j 0 ω) := by
    simp [w, sourceCode, hb, mul_sub, Finset.sum_sub_distrib]
  have hf := value_formula η τ H (X ω).val.1 (X ω).val.2
    (X ω).val.1.continuous (X ω).val.2.continuous (X ω).property.1
    w (fun s ↦ v ω s i) ((continuous_apply i).comp (v ω).continuous)
    (fun s hs ↦ by rw [hw]; exact he i s hs)
  have hl := pathValue_sum η τ H (X ω).val (Γ i) (fun j ↦ sourceCode hB j ω)
  change v ω H i = pathValue η τ (X ω).val.1 (X ω).val.2 H
    (∑ j, Γ i j • sourceCode hB j ω : C(ℝ≥0, ℝ)) at hf
  rw [hf, hl, matrixLoading_apply]
  rfl

end
end MindFormal.CompanionExchange

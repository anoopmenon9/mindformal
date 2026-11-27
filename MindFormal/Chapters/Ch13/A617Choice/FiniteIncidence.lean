import MindFormal.Run.A617Choice.FiniteIncidence
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.26.3, DW6.2 on the actual endogenous complete-history weights.
Their integrability and nonnegativity are derived from native admission
and the physical path. A measurable event indicator (indeed any [0,1]
event fraction) has a coefficient in [0,1] only with positive integrated
weight denominator. The exact baseline/event delivery factorization is
stated, with the initial bank, other-content term and innovation still
retained by DW6.1. Each kind keeps eta_b inside its own exponential;
no cancellation across kinds is made. The linear delivery calculation
identifies the III coefficient only for DW6.1's identity-k component.
The bounded monotone clipping response supplies an explicit failure of
additive delivery factorization for nonlinear k. No nonlinear response
is silently linearized. No mean or sampling-independence assertion. -/
@[clause "16.26" 3]
theorem result_16_26_3_L621
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a) :
    (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ∀ event : ℝ → ℝ, Measurable event →
      (∀ s ∈ Icc (0 : ℝ) t, event s ∈ Icc (0 : ℝ) 1) →
      0 < (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s) →
      ((∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s * event s) /
        (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s)) ∈ Icc (0 : ℝ) 1 ∧
      ∀ d₀ d₁ : ℝ,
        (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s * (d₀ + d₁ * event s)) =
          (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s) *
            (d₀ + d₁ * ((∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s * event s) /
              (∫ s in (0 : ℝ)..(t : ℝ), eventWeight E a i b v ω s)))) ∧
    (∀ (kind : Fin (n a)) (ω : Ω) (t : ℝ),
      Real.exp (∫ s in (0 : ℝ)..t, valueLoss E a i kind v ω s) =
        Real.exp ((E.observed.member a).η kind *
          ∫ s in (0 : ℝ)..t, retention E a i v s.toNNReal ω)) ∧
    ¬(∀ x y : ℝ, min (max (x + y) 0) 1 = min (max x 0) 1 + min (max y 0) 1) := by
  refine ⟨native_finite_incidence E a i b v, ?_, ?_⟩
  · intro kind ω t
    exact separate_learning_kernels E a i v ω t kind
  · intro h
    have hh := h 1 1
    norm_num at hh

end
end MindFormal.A617Choice

import MindTag
import MindFormal.Run.A641Awareness.CompleteRetention

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness.CompleteProjected
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- PV20.1 exact transverse retention for every supplied heterogeneous
complete continuation, at the printed zero-forcing/loading hold. -/
@[clause "23.10" 34]
theorem result_23_10_34_complete_L645
    (lower : ∀ a i j, (E.normal.range a).lower (.inl (i,j)) = none)
    (upper : ∀ a i j, (E.normal.range a).upper (.inl (i,j)) = none)
    {D : A → Type*} [∀ a, Finite (D a)] (b : (a : A) → D a → Fin (N a) → ℝ)
    (H : ℝ≥0)
    (hl : ∀ a i d, ∀ᵐ ω ∂μ,
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      ∀ j, CountableScopeRepair.CompleteProjection.loading E a
        (ProjectedHistory.rowFunctional i (b a d)) (t,ω) j = 0) :
    ∀ᵐ ω ∂μ, ∀ a i (t : ℝ≥0), t ≤ H →
      (∀ s ∈ Icc (0 : ℝ) t, vectorForcing E a ω i (b a) s = 0) →
      vector E a ω i (b a) t =
        doseRetention (loss E a ω i) t • vector E a ω i (b a) 0 := retention E lower upper b H hl

/-- Two protocols retain their own actual receiver exposure clocks.
No division by entering contrast is used, including zero contrast. Both
complete continuations share the original finite Brownian ground. -/
@[clause "23.10" 35]
theorem result_23_10_35_complete_L645
    (E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (lower : ∀ a i j, (E.normal.range a).lower (.inl (i,j)) = none)
    (upper : ∀ a i j, (E.normal.range a).upper (.inl (i,j)) = none)
    (lower' : ∀ a i j, (E'.normal.range a).lower (.inl (i,j)) = none)
    (upper' : ∀ a i j, (E'.normal.range a).upper (.inl (i,j)) = none)
    {D : A → Type*} [∀ a, Finite (D a)] (b : (a : A) → D a → Fin (N a) → ℝ)
    (H : ℝ≥0)
    (hl : ∀ a i d, ∀ᵐ ω ∂μ,
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      ∀ j, CountableScopeRepair.CompleteProjection.loading E a
        (ProjectedHistory.rowFunctional i (b a d)) (t,ω) j = 0)
    (hl' : ∀ a i d, ∀ᵐ ω ∂μ,
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      ∀ j, CountableScopeRepair.CompleteProjection.loading E' a
        (ProjectedHistory.rowFunctional i (b a d)) (t,ω) j = 0) :
    ∀ᵐ ω ∂μ, ∀ a i (t : ℝ≥0), t ≤ H →
      (∀ s ∈ Icc (0 : ℝ) t, vectorForcing E a ω i (b a) s = 0) →
      (∀ s ∈ Icc (0 : ℝ) t, vectorForcing E' a ω i (b a) s = 0) →
      vector E' a ω i (b a) 0 = vector E a ω i (b a) 0 →
      vector E' a ω i (b a) t =
        Real.exp (-((∫ s in (0 : ℝ)..(t : ℝ),loss E' a ω i s)-
          ∫ s in (0 : ℝ)..(t : ℝ),loss E a ω i s)) • vector E a ω i (b a) t := by
  filter_upwards [retention E lower upper b H hl,retention E' lower' upper' b H hl']
    with ω h₀ h₁ a i t ht hf hf' hi
  rw [h₁ a i t ht hf',h₀ a i t ht hf,hi]
  simp only [doseRetention,smul_smul,← Real.exp_add]
  congr 2
  ring

end
end MindFormal.A641Awareness.CompleteProjected

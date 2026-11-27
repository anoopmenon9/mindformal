import MindFormal.Run.CountableScopeRepair.CompleteVariation
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableScopeRepair.CompleteProjection
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration GroupsWorld
open scoped NNReal BigOperators

def valueCoefficients {N n : ℕ} {T Λ : Type*} (ell : Fin N × Fin n × T → ℝ) :
    CoordinateIndex (Fin N) n T Λ → ℝ
  | .inr (.inr (.inl p)) => ell p
  | _ => 0

theorem value_sum {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (ell : Fin N × Fin n × T → ℝ) (f : CoordinateIndex (Fin N) n T Λ → ℝ) :
    (∑ c, valueCoefficients ell c * f c) =
      ∑ p, ell p * f (.inr (.inr (.inl p))) := by
  simp [Fintype.sum_sum_type, valueCoefficients]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Countable J] in
theorem value_read (a : A) (ell : Fin (N a) × Fin (n a) × V a → ℝ)
    (t : ℝ≥0) (ω : Ω) : read E a (valueCoefficients ell) t ω =
    ∑ p, ell p * mindValue (E.observed.path a t ω) p.1 p.2.1 p.2.2 :=
  value_sum ell _

omit [Countable J] in
/-- Every value element and horizon uses the actual full III writer. -/
theorem value_writer (a : A) (ell : Fin (N a) × Fin (n a) × V a → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    (∑ c, valueCoefficients ell c * writer E a t ω c) =
      ∑ p, ell p * ((E.observed.member a).drift.presence
        (mindTrace (E.observed.path a t ω) p.1) * (E.observed.member a).drift.η p.2.1 *
          (E.observed.member a).drift.response
            (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
              (E.observed.path a t ω) p.2.2) p.2.1) := by
  rw [value_sum]
  rfl

/-- Fixed finite vector-value contrasts: the complete semimartingale
criterion, including arbitrary original stopping and signed value pushes. -/
theorem value_constancy (a : A) (ell : Fin (N a) × Fin (n a) × V a → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    (∀ᵐ ω ∂μ, ∀ t ≤ H,
      (∑ p, ell p * mindValue (E.observed.path a (stopTime (τ ω) t) ω) p.1 p.2.1 p.2.2) =
      ∑ p, ell p * mindValue (E.observed.path a 0 ω) p.1 p.2.1 p.2.2) ↔
    (∀ᵐ ω ∂μ, ∀ t ≤ H, finitePart E a (valueCoefficients ell) H (stopTime (τ ω) t) ω = 0) ∧
    (∀ᵐ ω ∂μ, ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      (t : WithTop ℝ≥0) ≤ τ ω → ∀ j, loading E a (valueCoefficients ell) (t, ω) j = 0) := by
  simpa only [value_read] using stopped_constancy_iff E a (valueCoefficients ell) H τ hτ

end
end MindFormal.CountableScopeRepair.CompleteProjection

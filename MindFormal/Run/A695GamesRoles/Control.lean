import MindFormal.Tools.A695GamesRoles.Returns
import MindFormal.Run.A678NativeRoles.Performance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeRoles
open scoped NNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p p' : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
  (S : PrimaryReturn A N n V Λ)

/-- A fixed-response control retains the declared actual payoff table and
the matched preparation/cost instrument. Only this named control freezes
the reply probabilities; no learning partner is silently replaced in the
main comparison. -/
def FixedResponseLaw : Prop :=
  ∀ (reply : ℕ → Set (OfferRecord A N n V Λ Unit)),
    (∀ j, MeasurableSet (reply j)) →
    ∀ (reward cost safe p0 : ℝ) (count : ℕ) (training training' : Ω → ℝ),
    Integrable training μ → Integrable training' μ →
    (∫ ω,training ω ∂μ)=(∫ ω,training' ω ∂μ) →
    (∀ j < count, μ.real ((actualRecord E p) ⁻¹' reply j)=p0) →
    (∀ᵐ ω ∂μ,S.raw E (actualRecord E p ω)=
      finiteReturn (fun j ↦ (actualRecord E p) ⁻¹' reply j) reward cost count ω+training ω) →
    (∀ᵐ ω ∂μ,S.raw E' (actualRecord E' p' ω)=(count:ℝ)*safe+training' ω) →
    ((∫ ω,S.raw E (actualRecord E p ω) ∂μ)-
      (∫ ω,S.raw E' (actualRecord E' p' ω) ∂μ) =
        (count:ℝ)*payoffGap reward cost safe p0)

theorem fixed_response_law : FixedResponseLaw E E' p p' S := by
  intro reply hr reward cost safe p0 count training training' hi hi' matched fixed table table'
  have hm (j : ℕ) : MeasurableSet ((actualRecord E p) ⁻¹' reply j) :=
    actualRecord_measurable E p (hr j)
  rw [integral_congr_ae table, integral_congr_ae table',
    integral_add (finiteReturn_integrable μ _ hm reward cost count) hi,
    integral_add (integrable_const _) hi',integral_const]
  simp only [probReal_univ,one_smul]
  rw [← matched]
  exact fixed_response_control μ _ hm reward cost safe p0 (∫ ω,training ω ∂μ) count fixed

end
end MindFormal.A695GamesRoles

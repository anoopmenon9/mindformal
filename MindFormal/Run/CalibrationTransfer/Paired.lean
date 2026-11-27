import MindFormal.Tools.CalibrationTransfer.Worlds
import MindFormal.Run.GivenCompleteHistory.Native
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

/-- The response sees the presented case stream and a common original seed.
It cannot inspect either world's private completion. Its output selects the
literal sample of the supplied complete native experiment. -/
def plusSample {Seed Ω : Type*} (response : (ℕ → PresentedCase) → Seed → Ω)
    (z : (ℕ → CoupledCase) × Seed) : Ω := response (plusPresented z.1) z.2

def minusSample {Seed Ω : Type*} (response : (ℕ → PresentedCase) → Seed → Ω)
    (z : (ℕ → CoupledCase) × Seed) : Ω := response (minusPresented z.1) z.2

theorem sample_equal {Seed Ω : Type*} (response : (ℕ → PresentedCase) → Seed → Ω) :
    plusSample response = minusSample response := by
  funext z
  exact full_response_equal response z.1 z.2

theorem measurable_plusSample {Seed Ω : Type*} [MeasurableSpace Seed]
    [MeasurableSpace Ω] (response : (ℕ → PresentedCase) → Seed → Ω)
    (hr : Measurable fun z : (ℕ → PresentedCase) × Seed ↦ response z.1 z.2) :
    Measurable (plusSample response) := by
  change Measurable ((fun z : (ℕ → PresentedCase) × Seed ↦ response z.1 z.2) ∘
    (fun z : (ℕ → CoupledCase) × Seed ↦ (plusPresented z.1, z.2)))
  apply hr.comp
  apply Measurable.prodMk _ measurable_snd
  apply (measurable_pi_iff).mpr
  intro n
  have hf : Measurable fun c : CoupledCase ↦ presented c.2.2.1 (plusCase c) :=
    measurable_of_finite _
  exact hf.comp ((measurable_pi_apply n).comp measurable_fst)

variable {Ω A J Seed : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (response : (ℕ → PresentedCase) → Seed → Ω)

/-- Equality of the full native objects is derived, not a coupling premise.
The full vector state contains gain, all values, relation writers, activities
and traces. The equations, original loading and actual return program are
those of E; no silent-race or latest-news restriction is imposed. -/
structure NativePair : Prop where
  states : ∀ z a t, E.observed.path a t (plusSample response z) =
    E.observed.path a t (minusSample response z)
  focus : ∀ z t, E.observed.rawMode t (plusSample response z) =
    E.observed.rawMode t (minusSample response z)
  clocks : ∀ z H, E.observed.records H (plusSample response z) =
    E.observed.records H (minusSample response z)
  received : ∀ z t, E.observed.input t (plusSample response z) =
    E.observed.input t (minusSample response z)
  lower : ∀ z a t, E.normal.lower a t (plusSample response z) =
    E.normal.lower a t (minusSample response z)
  upper : ∀ z a t, E.normal.upper a t (plusSample response z) =
    E.normal.upper a t (minusSample response z)
  original_drivers : ∀ z j t, B j t (plusSample response z) = B j t (minusSample response z)
  original_innovations : ∀ z k a c t,
    innovation E k a c (plusSample response z) t = innovation E k a c (minusSample response z) t
  loadings : ∀ z a t c j,
    (E.observed.member a).amplitude (E.observed.path a t (plusSample response z),
      E.observed.input t (plusSample response z) a,
      E.observed.rawMode t (plusSample response z) a) c j =
    (E.observed.member a).amplitude (E.observed.path a t (minusSample response z),
      E.observed.input t (minusSample response z) a,
      E.observed.rawMode t (minusSample response z) a) c j
  queries : ∀ z a χ t i, likelihood E.observed a χ t (plusSample response z) i =
    likelihood E.observed a χ t (minusSample response z) i
  causal_receipts : ∀ z t, E.observed.input t (plusSample response z) =
    E.receipts.emit t (fun a ↦ actionPast t
      (E.observed.records ⌈t⌉₊ (plusSample response z) a false).val) (plusSample response z)

theorem native_pair : NativePair E response := by
  have hs := sample_equal response
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals first | exact E.receipts.actual _ _ | simp only [hs]

end
end MindFormal.CalibrationTransfer

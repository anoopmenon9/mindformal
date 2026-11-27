import MindTag
import MindFormal.Run.A640Standards.Encounter
import MindFormal.Tools.A630EncounterLaws.Obedience

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards.NativeRows
open scoped NNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (p : EncounterProtocol (Ω:=Ω) (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) (X:=X))
  (π : Measure X) [IsProbabilityMeasure π]

/-- OM2 section 5: all complete-signal measurable deviations use the
actual full native record law. Bounded outside-action payoffs include
missing records. Strict unnormalized margins pay 2 U epsilon; positive
actual signal mass is established before conditioning and division. -/
@[clause "19.15" 15]
theorem result_19_15_15_L631
    (Q : Measure (OfferRecord A N n V Λ Unit)) [IsProbabilityMeasure Q]
    (signal : Set (OfferRecord A N n V Λ Unit)) (hs : MeasurableSet signal)
    (obey deviate : OfferRecord A N n V Λ Unit → ℝ)
    (ho : Measurable obey) (hd : Measurable deviate) {U ε d : ℝ}
    (range : ∀ y, obey y ∈ Icc 0 U ∧ deviate y ∈ Icc 0 U)
    (error : Page.totalVariation (p.kernel E ∘ₘ π) Q ≤ ε)
    (strict : 2*U*ε < ∫ y, signal.indicator (fun y ↦ obey y-deviate y) y ∂Q)
    (positive : 0 < d) (mass : d ≤ (p.kernel E ∘ₘ π).real signal) :
    |(∫ y, signal.indicator (fun y ↦ obey y-deviate y) y ∂(p.kernel E ∘ₘ π))-
      (∫ y, signal.indicator (fun y ↦ obey y-deviate y) y ∂Q)| ≤ 2*U*ε ∧
    0 < (∫ y, signal.indicator (fun y ↦ obey y-deviate y) y ∂(p.kernel E ∘ₘ π)) ∧
      0 < ∫ y, obey y-deviate y ∂cond (p.kernel E ∘ₘ π) signal :=
  ⟨signal_obedience _ _ signal hs obey deviate ho hd range error,
    strict_signal_obedience _ _ signal hs obey deviate ho hd range error strict positive mass⟩

end
end MindFormal.A630EncounterLaws

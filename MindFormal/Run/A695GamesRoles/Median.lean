import MindFormal.Tools.A695GamesRoles.Median
import MindFormal.Run.A678NativeEncounter.Encounter
import MindFormal.Run.A630GameLearning.NativeCredit

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeEncounter
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {Pending History Mark : Type*}
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]

abbrev RoundInstrument := Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark)

def roundNumerator (D : ℕ → RoundInstrument (Ω := Ω) (Pending := Pending)
    (History := History) (Mark := Mark))
    (complete : ℕ → Set (OfferRecord A N n V Λ Mark))
    (median : ℕ → OfferRecord A N n V Λ Mark → ℝ) (cut : ℝ) (j : ℕ) : ℝ :=
  (μ.map (D j |>.record E)).real (complete j ∩ {r | median j r ≤ cut})

def roundDenominator (D : ℕ → RoundInstrument (Ω := Ω) (Pending := Pending)
    (History := History) (Mark := Mark))
    (complete : ℕ → Set (OfferRecord A N n V Λ Mark)) (j : ℕ) : ℝ :=
  (μ.map (D j |>.record E)).real (complete j)

/-- IG1.1 on actual free-completed group responses. The median is the
declared numerical statistic of the whole joint response record. Its
computation need not impose independence between group members. -/
theorem native_lower_tail (floor : FloorOnly E)
    (D : ℕ → RoundInstrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark))
    (complete : ℕ → Set (OfferRecord A N n V Λ Mark))
    (median : ℕ → OfferRecord A N n V Λ Mark → ℝ)
    (hfree : ∀ j, MeasurableSet (complete j)) (hmedian : ∀ j, Measurable (median j))
    (positive : ∀ j ≤ 3, 0 < roundDenominator E D complete j) :
    (∀ j, (D j).kernel E ∘ₘ μ.map ((D j).enter E) = μ.map ((D j).record E)) ∧
    (∀ j cut, MeasurableSet {r | median j r ≤ cut}) ∧
    ∀ cut : ℝ,
      ((cond (μ.map (D 0 |>.record E)) (complete 0)).real {r | median 0 r ≤ cut} ≤
        (cond (μ.map (D 3 |>.record E)) (complete 3)).real {r | median 3 r ≤ cut} ↔
      0 ≤ tailIncrement (roundNumerator E D complete median cut)
          (roundDenominator E D complete) 0 +
        tailIncrement (roundNumerator E D complete median cut)
          (roundDenominator E D complete) 1 +
        tailIncrement (roundNumerator E D complete median cut)
          (roundDenominator E D complete) 2) := by
  refine ⟨fun j ↦ (D j).marginal E floor,
    fun j cut ↦ (hmedian j) measurableSet_Iic, ?_⟩
  intro cut
  rw [A640Standards.KernelError.conditional_real _ _ _ (hfree 0),
    A640Standards.KernelError.conditional_real _ _ _ (hfree 3)]
  exact tail_order_iff (roundNumerator E D complete median cut) (roundDenominator E D complete) positive

end
end MindFormal.A695GamesRoles

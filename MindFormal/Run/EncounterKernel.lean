import MindFormal.Run.PhysicalGroup
import MindFormal.Run.FiniteClockMeasurability
import Mathlib.Probability.Kernel.CondDistrib
set_option linter.style.header false

/-! The conditional marked encounter, common to transactions, market
ledgers, games and messages. The entering record is declared explicitly;
there is no claim that the physical state alone is Markov. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The whole output record is conditioned together. Prices, refusals,
deadlines, reports, deliveries, terminal states and clocks can all remain
coordinates, with their dependence retained. -/
def encounterKernel {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (enter : Ω → X) (record : Ω → Y) : Kernel X Y :=
  condDistrib record enter μ

/-- TX1.1, MC1.1: the constructed regular conditional distribution gives
the exact conditional accounting identity for every integrable record read.
Measurability of the entering and complete output record is named. A Markov
property at a random encounter is an additional claim, not inferred here. -/
theorem encounter_conditional_read {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (enter : Ω → X) (record : Ω → Y)
    (he : Measurable enter) (hr : Measurable record) (f : Y → ℝ)
    (hf : StronglyMeasurable f) (hi : Integrable (fun ω ↦ f (record ω)) μ) :
    μ[fun ω ↦ f (record ω) | MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ r, f r ∂encounterKernel μ enter record (enter ω) :=
  condExp_ae_eq_integral_condDistrib he hr.aemeasurable hf hi

/-- A finite projection of the actual joint marked encounter. The weights
may already integrate an entering invariant law, with refusals retained. -/
structure MarkedMass (R : Type*) [Fintype R] where
  mass : R → ℝ
  nonnegative : ∀ r, 0 ≤ mass r
  total : ∑ r, mass r = 1

namespace MarkedMass
variable {R P : Type*} [Fintype R] [Fintype P] [DecidableEq P]

/-- Push the probability space through the actual finite mark. All
correlations and every default mark survive this construction. -/
def ofLaw {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSingletonClass R] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : Ω → R) (hm : Measurable mark) : MarkedMass R where
  mass := fun r ↦ μ.real (mark ⁻¹' {r})
  nonnegative := fun _ ↦ measureReal_nonneg
  total := by
    have h := sum_measureReal_preimage_singleton (μ := μ) Finset.univ
      (fun r _ ↦ hm (measurableSet_singleton r))
    simpa using h

def accepted (M : MarkedMass R) (ok : R → Bool) : ℝ :=
  ∑ r, if ok r then M.mass r else 0

def price (M : MarkedMass R) (ok : R → Bool) (read : R → P) (p : P) : ℝ :=
  (∑ r, if ok r ∧ read r = p then M.mass r else 0) / M.accepted ok

/-- PM1.4: conditioning the complete joint law on actual acceptance gives
a normalized price distribution. No independent-acceptance or independent-
quote factorization is used; positive accepted mass is indispensable. -/
theorem accepted_price_normalized (M : MarkedMass R) (ok : R → Bool) (read : R → P)
    (hp : 0 < M.accepted ok) :
    (∀ p, 0 ≤ M.price ok read p) ∧ (∑ p, M.price ok read p) = 1 := by
  classical
  constructor
  · intro p
    apply div_nonneg _ hp.le
    exact Finset.sum_nonneg (fun r _ ↦ by
      split_ifs <;> first | exact M.nonnegative r | exact le_rfl)
  · simp only [price, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have h : (∑ r, ∑ p, if ok r = true ∧ read r = p then M.mass r else 0) = M.accepted ok := by
      unfold accepted
      apply Finset.sum_congr rfl
      intro r _
      cases ok r <;> simp [eq_comm]
    rw [h, div_self hp.ne']

/-- OM1.1: time sampling weights marked encounters by their full duration.
The positive mean duration is a named occupation hypothesis; existence or
convergence to a stationary encounter distribution is not asserted. -/
def timeRead (M : MarkedMass R) (duration reward : R → ℝ) : ℝ :=
  (∑ r, M.mass r * reward r) / (∑ r, M.mass r * duration r)

/-- Equal encounter durations cancel from an encounter-normalized read. -/
theorem equal_duration_corner (M : MarkedMass R) (f : R → ℝ) {h : ℝ} (hh : h ≠ 0) :
    M.timeRead (fun _ ↦ h) (fun r ↦ h * f r) = ∑ r, M.mass r * f r := by
  unfold timeRead
  simp_rw [show ∀ r, M.mass r * (h * f r) = h * (M.mass r * f r) from fun _ ↦ by ring]
  rw [← Finset.mul_sum, ← Finset.sum_mul, M.total, one_mul]
  exact mul_div_cancel_left₀ _ hh

end MarkedMass
end
end MindFormal

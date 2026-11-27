import MindFormal.Run.A897NativeProbability.StoppedValueControl
import MindFormal.Run.A674GeneralNoise.Continuation
import MindFormal.Run.A672Repairs.OriginalL2
import MindFormal.Run.CountableScopeRepair.CompleteVariation
import MindFormal.Tools.A699Shared.ConstantRows
set_option linter.style.header false

/-! Constant additive value rows identify the actual III coordinate on
every finite horizon. The native equation windows and their coverage remove
the localization; zero value push is derived from the ordinary floor. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter ItoFiltration
open CountableScopeRepair CountableScopeRepair.CompleteProjection A672Repairs A699Shared
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators Matrix

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Fintype J] in
theorem value_push_zero (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ a t (i : ValueIndex (Fin (N a)) (n a) (V a)),
      E.observed.push a t ω (.inr (.inr (.inl i))) = 0 := by
  filter_upwards [E.normal.net, E.normal.lower_absent, E.normal.upper_absent]
    with ω hn hl hu a t i
  rw [hn a t]
  change E.normal.lower a t ω (.inr (.inr (.inl i))) -
    E.normal.upper a t ω (.inr (.inr (.inl i))) = 0
  rw [hl a _ (floor.values a i.1 i.2.1 i.2.2) t,
    hu a _ (floor.upper a _) t, sub_self]

/-- This is the literal III equation, including the full pool, D4 and
live native mode and feedback input. Only its additive value loading is
constant; no inverse of activity or relation noise is used. -/
theorem constant_value_equation (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ)
    (hσv : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inr (.inl i))) j = σv i j)
    (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, ∀ i : ValueIndex (Fin (N a)) (n a) (V a),
      E.observed.path a t ω (.inr (.inr (.inl i))) =
        E.observed.path a 0 ω (.inr (.inr (.inl i))) +
          (∫ s in Ioc 0 t, valueDrift (E.observed.member a).drift
            (E.observed.input s ω a) (E.observed.rawMode s ω a)
            (E.observed.path a s ω) i ∂timeMeasure) +
          ∑ j, σv i j * (B j t ω - B j 0 ω) := by
  let hrow (i : ValueIndex (Fin (N a)) (n a) (V a)) :
      OriginalL2 (ℱ := ℱ) (μ := μ) H
        (coordinateLoading E a (.inr (.inr (.inl i)))) := by
    refine ⟨constantOriginalRow H (σv i), ?_⟩
    have hc := ae_time_of_pred (ae_all_iff.mpr fun j ↦
      coeFn_constRow (ℱ := ℱ) (μ := μ) H (σv i j))
    filter_upwards [hc] with ω hω
    filter_upwards [hω] with t ht j
    exact (ht j).trans (hσv _ i j).symm
  have hid (i : ValueIndex (Fin (N a)) (n a) (V a)) :=
    (coordinate_originalL2 E a H (.inr (.inr (.inl i))) (hrow i)).1
  filter_upwards [ae_all_iff.mpr hid, value_push_zero E floor,
    ae_all_iff.mpr fun i : ValueIndex (Fin (N a)) (n a) (V a) ↦
      constantOriginalRow_integral hB H (σv i)] with ω hi hp hr t ht i
  have he := hi i t ht
  change coordinateInnovation E a (.inr (.inr (.inl i))) t ω =
    rowCont hB H (constantOriginalRow H (σv i)) t ω at he
  rw [hr i t, min_eq_left ht] at he
  change E.observed.path a t ω (.inr (.inr (.inl i))) -
    E.observed.path a 0 ω (.inr (.inr (.inl i))) -
      (∫ s in Ioc 0 t, valueDrift (E.observed.member a).drift
        (E.observed.input s ω a) (E.observed.rawMode s ω a)
        (E.observed.path a s ω) i ∂timeMeasure) -
      E.observed.push a t ω (.inr (.inr (.inl i))) = _ at he
  rw [hp a t i] at he
  linarith only [he]

end
end MindFormal.A897NativeProbability

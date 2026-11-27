import MindFormal.Run.A897NativeProbability.ConstantValues
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Tools.A907OutputSupport.PathComparison
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Coordinate equations of an actual complete experiment whose member has
constant additive rows in the named coordinates. Activity keeps its zero floor
and push; traces have neither noise nor push. The action guards are read from
the same path. These are pathwise consequences of the native equations. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter ItoFiltration
open CountableScopeRepair CountableScopeRepair.CompleteProjection A672Repairs A699Shared
open A897NativeProbability
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Any coordinate with a constant original row is its start, its integrated
assembled drift, its normal push and the row's source increments. -/
theorem constant_coordinate_equation (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (σc : J → ℝ) (hσc : ∀ z j, (E.observed.member a).amplitude z c j = σc j) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, E.observed.path a t ω c = E.observed.path a 0 ω c +
      (∫ s in Ioc 0 t, writer E a s ω c ∂timeMeasure) + E.observed.push a t ω c +
        ∑ j, σc j * (B j t ω - B j 0 ω) := by
  let hrow : OriginalL2 (ℱ := ℱ) (μ := μ) H (coordinateLoading E a c) := by
    refine ⟨constantOriginalRow H σc, ?_⟩
    have hc := ae_time_of_pred (ae_all_iff.mpr fun j ↦
      coeFn_constRow (ℱ := ℱ) (μ := μ) H (σc j))
    filter_upwards [hc] with ω hω
    filter_upwards [hω] with t ht j
    exact (ht j).trans (hσc _ j).symm
  filter_upwards [(coordinate_originalL2 E a H c hrow).1,
    constantOriginalRow_integral hB H σc] with ω hi hr t ht
  have he := hi t ht
  change coordinateInnovation E a c t ω = rowCont hB H (constantOriginalRow H σc) t ω at he
  rw [hr t, min_eq_left ht] at he
  change E.observed.path a t ω c - E.observed.path a 0 ω c -
    (∫ s in Ioc 0 t, writer E a s ω c ∂timeMeasure) - E.observed.push a t ω c = _ at he
  linarith only [he]

theorem activity_writer_le (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (a : A) (i : Fin (N a)) (s : ℝ≥0) (ω : Ω)
    (hx : 0 ≤ mindActivity (E.observed.path a s ω) i) :
    writer E a s ω (.inr (.inl i)) ≤ (E.observed.member a).activity.ν := by
  change (E.observed.member a).drift.activity.ν * (normalizedTarget
    (E.observed.member a).drift.activity.σ (E.observed.member a).drift.activity.g
    (assembledInputs (E.observed.member a).drift (E.observed.input s ω a)
      (E.observed.rawMode s ω a) (E.observed.path a s ω)) i -
    mindActivity (E.observed.path a s ω) i) ≤ (E.observed.member a).activity.ν
  have hT := assembledTarget_bounds (E.observed.member a).drift (E.observed.input s ω a)
    (E.observed.rawMode s ω a) (E.observed.path a s ω) i
  have hν : 0 < (E.observed.member a).activity.ν := (E.observed.member a).activity.ν_pos
  have hg : (E.observed.member a).activity.g < 1 := (E.observed.member a).activity.g_lt_one
  have hg0 : 0 < (E.observed.member a).activity.g := (E.observed.member a).activity.g_pos
  change (E.observed.member a).activity.ν * (normalizedTarget
    (E.observed.member a).activity.σ (E.observed.member a).activity.g _ i -
    mindActivity (E.observed.path a s ω) i) ≤ _
  have h1 : normalizedTarget (E.observed.member a).activity.σ
      (E.observed.member a).activity.g (assembledInputs (E.observed.member a).drift
        (E.observed.input s ω a) (E.observed.rawMode s ω a) (E.observed.path a s ω)) i -
      mindActivity (E.observed.path a s ω) i ≤ 1 := by
    have := hT.2
    change normalizedTarget (E.observed.member a).activity.σ
      (E.observed.member a).activity.g _ i < 1 - (E.observed.member a).activity.g at this
    linarith
  nlinarith

end
end MindFormal.A907OutputSupport

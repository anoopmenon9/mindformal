import MindFormal.Tools.A695GamesRoles.TradeNoise
import MindFormal.Tools.GroupsWorld.RowCutMaximal
import MindFormal.Tools.GroupsWorld.ElementaryVariation
import MindFormal.Tools.A617Settling.BoundedSteps

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld ItoFiltration
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

namespace KnownAtStop

theorem mono {τ σ : Ω → WithTop ℝ≥0} {Z : Ω → ℝ}
    (known : KnownAtStop (ℱ := ℱ) τ Z) (hσ : IsStoppingTime ℱ σ)
    (order : ∀ ω, τ ω ≤ σ ω) : KnownAtStop (ℱ := ℱ) σ Z := by
  intro t
  have hm := (known t).indicator (hσ t)
  convert hm using 1
  funext ω
  by_cases h : σ ω ≤ (t : WithTop ℝ≥0)
  · simp only [indicator_apply,mem_ofPred_eq,ite_eq_left h,ite_eq_left ((order ω).trans h)]
  · simp only [indicator_apply,mem_ofPred_eq,ite_eq_right h]

theorem clip {τ : Ω → WithTop ℝ≥0} {Z : Ω → ℝ}
    (known : KnownAtStop (ℱ := ℱ) τ Z) {C : ℝ} (hC : 0 ≤ C) :
    KnownAtStop (ℱ := ℱ) τ (fun ω ↦ A617Settling.clip C (Z ω)) := by
  intro t
  have hm : Measurable[ℱ t] (fun ω ↦ max (-C) (min C
      ({ω | τ ω ≤ (t:WithTop ℝ≥0)}.indicator Z ω))) :=
    measurable_const.max (measurable_const.min (known t))
  convert hm using 1
  funext ω
  unfold A617Settling.clip
  by_cases h : τ ω ≤ (t : WithTop ℝ≥0)
  · simp only [indicator_apply,mem_ofPred_eq,ite_eq_left h]
  · simp only [indicator_apply,mem_ofPred_eq,ite_eq_right h]
    simp [min_eq_right hC, max_eq_right (by linarith : -C ≤ 0)]

end KnownAtStop

/-- The row for a past-selected coefficient held between two actual
stopping times. Subtracting the two post-trade rows retains all original
shared sources and includes the right endpoint of the holding interval. -/
def tradeBand (T : ℝ≥0) {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (order : ∀ ω, τ ω ≤ σ ω) {Z : Ω → ℝ}
    (known : KnownAtStop (ℱ := ℱ) τ Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) : OriginalRow ℱ μ T J :=
  rowWeight T (afterStop τ Z) (afterStop_predictable hτ known) (afterStop_bound hC) f-
  rowWeight T (afterStop σ Z) (afterStop_predictable hσ (known.mono hσ order)) (afterStop_bound hC) f

theorem tradeBand_coe (T : ℝ≥0) {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (order : ∀ ω, τ ω ≤ σ ω) {Z : Ω → ℝ}
    (known : KnownAtStop (ℱ := ℱ) τ Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) (j : J) :
    ⇑(tradeBand T hτ hσ order known hC f j) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ (if τ z.2 < (z.1:WithTop ℝ≥0) ∧ (z.1:WithTop ℝ≥0) ≤ σ z.2
        then Z z.2 else 0)*f j z := by
  filter_upwards [Lp.coeFn_sub
    (rowWeight T (afterStop τ Z) (afterStop_predictable hτ known) (afterStop_bound hC) f j)
    (rowWeight T (afterStop σ Z) (afterStop_predictable hσ (known.mono hσ order)) (afterStop_bound hC) f j),
    coeFn_mulWeight T (afterStop τ Z) (afterStop_predictable hτ known) (afterStop_bound hC) (f j),
    coeFn_mulWeight T (afterStop σ Z) (afterStop_predictable hσ (known.mono hσ order))
      (afterStop_bound hC) (f j)] with z hs ht hu
  change ((rowWeight T (afterStop τ Z) (afterStop_predictable hτ known) (afterStop_bound hC) f j)-
    (rowWeight T (afterStop σ Z) (afterStop_predictable hσ (known.mono hσ order))
      (afterStop_bound hC) f j)) z = _
  change (rowWeight T (afterStop τ Z) (afterStop_predictable hτ known) (afterStop_bound hC) f j) z = _ at ht
  change (rowWeight T (afterStop σ Z) (afterStop_predictable hσ (known.mono hσ order))
    (afterStop_bound hC) f j) z = _ at hu
  rw [hs,Pi.sub_apply,ht,hu]
  unfold afterStop
  have ho := order z.2
  by_cases hu' : σ z.2 < (z.1:WithTop ℝ≥0)
  · have ht' := lt_of_le_of_lt ho hu'
    have hn : ¬(τ z.2 < (z.1:WithTop ℝ≥0) ∧ (z.1:WithTop ℝ≥0) ≤ σ z.2) :=
      fun h ↦ not_le_of_gt hu' h.2
    simp only [ite_eq_left ht',ite_eq_left hu',ite_eq_right hn,sub_self,zero_mul]
  · have hu'' := le_of_not_gt hu'
    by_cases ht' : τ z.2 < (z.1:WithTop ℝ≥0)
    · simp only [ite_eq_left ht',ite_eq_right hu',ite_eq_left (And.intro ht' hu''),
        zero_mul,sub_zero]
    · have hn : ¬(τ z.2 < (z.1:WithTop ℝ≥0) ∧ (z.1:WithTop ℝ≥0) ≤ σ z.2) :=
        fun h ↦ ht' h.1
      simp only [ite_eq_right ht',ite_eq_right hu',ite_eq_right hn,zero_mul,sub_self]

variable [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

theorem tradeBand_terminal (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (order : ∀ ω, τ ω ≤ σ ω) {Z : Ω → ℝ}
    (known : KnownAtStop (ℱ := ℱ) τ Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    rowCont hB T (tradeBand T hτ hσ order known hC f) T =ᵐ[μ] fun ω ↦
      Z ω*(rowCont hB T f (min (σ ω) T).untopA ω-
        rowCont hB T f (min (τ ω) T).untopA ω) := by
  have hs := rowCont_sub hB T
    (rowWeight T (afterStop τ Z) (afterStop_predictable hτ known) (afterStop_bound hC) f)
    (rowWeight T (afterStop σ Z) (afterStop_predictable hσ (known.mono hσ order)) (afterStop_bound hC) f)
  filter_upwards [hs, afterStop_integral hB T hτ known hC f,
    afterStop_integral hB T hσ (known.mono hσ order) hC f] with ω hs ht hu
  change rowCont hB T (_-_) T ω = _
  rw [← hs T,ht,hu]
  ring

end
end MindFormal.A695GamesRoles

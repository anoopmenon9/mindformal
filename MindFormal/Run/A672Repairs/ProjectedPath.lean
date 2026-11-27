import MindFormal.Run.A672Repairs.OriginalL2
import MindFormal.Run.A641Awareness.ProjectedObservable
import MindFormal.Run.CountableScopeRepair.CompleteVariation
import MindFormal.Tools.A672Repairs.RadialCalculus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair
open CountableScopeRepair.CompleteProjection A641Awareness Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable D] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (a : A) (Q : D → Fin (N a) → ℝ) (i : Fin (N a)) (H : ℝ≥0)

def projectedState (t : ℝ≥0) (ω : Ω) (k : D) : ℝ :=
  linearForm (relationWeights Q i k) (E.observed.path a (min t H) ω)

omit [Countable D] [Countable J] in
theorem projectedState_continuous (ω : Ω) :
    Continuous fun t ↦ projectedState E a Q i H t ω := by
  apply continuous_pi
  intro k
  exact (linearForm (relationWeights Q i k)).continuous.comp
    ((E.observed.continuous a ω).comp (continuous_id.min continuous_const))

omit [Countable D] [Countable J] in
theorem projectedState_adapted : StronglyAdapted ℱ (projectedState E a Q i H) := by
  intro t
  exact (continuous_pi fun k ↦ (linearForm (relationWeights Q i k)).continuous).comp_stronglyMeasurable
    ((E.observed.adapted a (min t H)).mono (ℱ.mono (min_le_left t H)))

omit [Countable J] in
theorem projectedState_predictable : IsStronglyPredictable ℱ (projectedState E a Q i H) :=
  (projectedState_adapted E a Q i H).isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (projectedState_continuous E a Q i H ω).continuousWithinAt

def projectedFV (h : ∀ k,OriginalL2 (ℱ:=ℱ) (μ:=μ) H
    (loading E a (relationWeights Q i k))) (k : D) (t : ℝ≥0) (ω : Ω) : ℝ :=
  projectedState E a Q i H t ω k - projectedState E a Q i H 0 ω k -
    rowCont hB H (h k).row t ω

omit [Countable D] [Countable J] in
theorem projected_decomposition (h : ∀ k,OriginalL2 (ℱ:=ℱ) (μ:=μ) H
    (loading E a (relationWeights Q i k))) :
    ∀ᵐ ω ∂μ,∀ t k, projectedState E a Q i H t ω k =
      projectedState E a Q i H 0 ω k + projectedFV E a Q i H h k t ω +
        rowCont hB H (h k).row t ω := by
  exact .of_forall fun ω t k ↦ by unfold projectedFV; ring

omit [Countable J] in
theorem projectedFV_measurable (h : ∀ k,OriginalL2 (ℱ:=ℱ) (μ:=μ) H
    (loading E a (relationWeights Q i k))) (k : D) (t : ℝ≥0) :
    Measurable (projectedFV E a Q i H h k t) := by
  have hm (s : ℝ≥0) := ((projectedState_adapted E a Q i H s).mono (ℱ.le s)).measurable
  exact (((measurable_pi_apply k).comp (hm t)).sub
    ((measurable_pi_apply k).comp (hm 0))).sub
      (((rowCont_adapted hB H (h k).row t).mono (ℱ.le t)).measurable)

omit [Countable D] [Countable J] in
theorem projectedFV_continuous (h : ∀ k,OriginalL2 (ℱ:=ℱ) (μ:=μ) H
    (loading E a (relationWeights Q i k))) (k : D) :
    ∀ᵐ ω ∂μ,Continuous fun t ↦ projectedFV E a Q i H h k t ω := by
  filter_upwards [rowCont_continuous hB H (h k).row] with ω hm
  exact ((((continuous_apply k).comp (projectedState_continuous E a Q i H ω)).sub
    continuous_const).sub hm)

theorem projectedFV_native (h : ∀ k,OriginalL2 (ℱ:=ℱ) (μ:=μ) H
    (loading E a (relationWeights Q i k))) :
    ∀ᵐ ω ∂μ,∀ t ≤ H,∀ k,projectedFV E a Q i H h k t ω =
      finitePart E a (relationWeights Q i k) H t ω := by
  have hi (k : D) := originalL2_identifies (h k)
    (window E a (relationWeights Q i k) H) (window_covers E a (relationWeights Q i k) H)
  filter_upwards [ae_all_iff.mpr hi] with ω hi t ht k
  have he := accounting E a (relationWeights Q i k) H ω ht
  rw [hi k t ht] at he
  simpa only [projectedFV,projectedState,min_eq_left ht,zero_min,
    linearForm_apply,CompleteProjection.read] using (sub_eq_iff_eq_add.mpr he)

theorem projectedFV_variation (h : ∀ k,OriginalL2 (ℱ:=ℱ) (μ:=μ) H
    (loading E a (relationWeights Q i k))) (k : D) :
    ∀ᵐ ω ∂μ,BoundedVariationOn (fun t ↦ projectedFV E a Q i H h k t ω) (Icc 0 H) := by
  filter_upwards [projectedFV_native E a Q i H h,
    finitePart_variation E a (relationWeights Q i k) H] with ω he hv
  unfold BoundedVariationOn
  rw [eVariationOn.congr (fun t ht ↦ he t ht.2 k)]
  exact hv

end
end MindFormal.A672Repairs

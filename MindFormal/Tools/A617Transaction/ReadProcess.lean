import MindFormal.Tools.GroupsWorld.LocalizedIto
import MindFormal.Tools.GroupsWorld.RowHorizon
import MindFormal.Tools.GroupsWorld.RowVariation
import MindFormal.Tools.A595Trade.ReadSurvival

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option maxSynthPendingDepth 12

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology BigOperators
attribute [local instance] Classical.decEq

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Fintype I] in
theorem continuousPredictable [Finite I] {X : ℝ≥0 → Ω → I → ℝ}
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun s ↦ X s ω) :
    IsStronglyPredictable ℱ X := by
  let _ := Fintype.ofFinite I
  exact ha.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hc ω).continuousWithinAt

omit [Countable J] in
theorem rowCont_sum (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {K : Type*} (s : Finset K) (f : K → OriginalRow ℱ μ H J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB H (∑ i ∈ s, f i) t ω=∑ i ∈ s, rowCont hB H (f i) t ω := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using rowCont_loading_zero hB H
  | @insert i s hi ih =>
    filter_upwards [ih,rowCont_add hB H (f i) (∑ j ∈ s, f j)] with ω hω ha t
    simpa only [Finset.sum_insert hi,hω t] using ha t

omit [Countable J] in
/-- Restriction and predictable multiplication commute on the original
loading, including the joint original-source identity. -/
theorem horizon_weight {H T : ℝ≥0} (hTH : T ≤ H)
    (f : OriginalRow ℱ μ H J) (w v : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) (hv : IsStronglyPredictable ℱ v)
    {C D : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (hD : ∀ t ω, |v t ω| ≤ D)
    (he : ∀ t ≤ T, ∀ ω, w t ω=v t ω) :
    rowWeight T v hv hD (horizonRow hTH f)=horizonRow hTH (rowWeight H w hw hC f) := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [
    coeFn_mulWeight T v hv hD (horizonRow hTH f j),
    horizonRestrict_ae hTH (rowWeight H w hw hC f j),
    horizonRestrict_ae hTH (f j),
    (ae_mono (predMeasure_mono (ℱ := ℱ) (μ := μ) hTH))
      (coeFn_mulWeight H w hw hC (f j)),
    ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) T] with z ht hr hf hH hz
  change mulWeight T v hv hD (horizonRestrict hTH (f j)) z=
    v z.1 z.2 * horizonRestrict hTH (f j) z at ht
  change horizonRestrict hTH (mulWeight H w hw hC (f j)) z=
    mulWeight H w hw hC (f j) z at hr
  exact ht.trans ((congrArg (v z.1 z.2 * ·) hf).trans
    ((congrArg (· * (f j) z) (he z.1 hz.1.2 z.2).symm).trans
      (hH.symm.trans hr.symm)))

def readRow (H : ℝ≥0) {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → Ω → I → ℝ} (hp : IsStronglyPredictable ℱ X)
    {C : ℝ} (hC : ∀ i t ω, |stateFirst F (X t ω) i| ≤ C)
    (f : I → OriginalRow ℱ μ H J) : OriginalRow ℱ μ H J :=
  ∑ i, rowWeight H (stateGradientProcess F X i) (stateGradient_predictable hF hp i) (hC i) (f i)

/-- The finite part is a continuous version determined by the actual
read and its DERIVED gradient loading. The following theorem identifies it
with the complete Stieltjes and Hessian/cross-covariance terms at every
chosen time. An adverse-variation assumption on this process therefore
controls the full read, including singular physical-floor push. -/
def readFinitePart (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → Ω → I → ℝ} (hp : IsStronglyPredictable ℱ X)
    {C : ℝ} (hC : ∀ i t ω, |stateFirst F (X t ω) i| ≤ C)
    (f : I → OriginalRow ℱ μ H J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  F (X t ω)-F (X 0 ω)-rowCont hB H (readRow H hF hp hC f) t ω

omit [Countable J] in
theorem readFinitePart_accounting (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → Ω → I → ℝ} (hp : IsStronglyPredictable ℱ X)
    {C : ℝ} (hC : ∀ i t ω, |stateFirst F (X t ω) i| ≤ C)
    (f : I → OriginalRow ℱ μ H J) (t : ℝ≥0) (ω : Ω) :
    F (X t ω)=F (X 0 ω)+readFinitePart hB H hF hp hC f t ω+
      rowCont hB H (readRow H hF hp hC f) t ω := by
  unfold readFinitePart
  ring

theorem readFinitePart_ito (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (f : I → OriginalRow ℱ μ H J) (c : Ω → I → ℝ)
    (A : I → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → I → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s i, X s ω i=c ω i+A i s ω+rowCont hB H (f i) s ω)
    (hc : Measurable c) (ha : StronglyAdapted ℱ X)
    (hAc : ∀ i ω, Continuous fun s ↦ A i s ω)
    (hAm : ∀ i s, Measurable (A i s))
    (hAv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 H))
    (hXc : ∀ ω, Continuous fun s ↦ X s ω)
    {C : ℝ} (hC : ∀ i s ω, |stateFirst F (X s ω) i| ≤ C)
    (T : ℝ≥0) (hTH : T ≤ H) :
    ∀ᵐ ω ∂μ, readFinitePart hB H hF (continuousPredictable ha hXc) hC f T ω=
      finiteStieltjes F (fun s ↦ X (min s T) ω) (fun s i ↦ A i (min s T) ω) T+
        (1/2:ℝ)*finiteCovarianceTerm F T (fun i ↦ horizonRow hTH (f i))
          (fun s ω ↦ X (min s T) ω) ω := by
  let Y := fun s ω ↦ X (min s T) ω
  have hYa : StronglyAdapted ℱ Y := fun s ↦
    (ha (min s T)).mono (ℱ.mono (min_le_left s T))
  have hYc : ∀ ω, Continuous fun s ↦ Y s ω := fun ω ↦
    (hXc ω).comp (continuous_id.min continuous_const)
  have hp := continuousPredictable hYa hYc
  have hCY : ∀ i s ω, |stateFirst F (Y s ω) i| ≤ C := fun i s ω ↦ hC i (min s T) ω
  have hYe : ∀ᵐ ω ∂μ, ∀ s i, Y s ω i=c ω i+A i (min s T) ω+
      rowCont hB T (horizonRow hTH (f i)) s ω := by
    filter_upwards [hX,ae_all_iff.mpr (fun i ↦ rowCont_horizon hB hTH (f i))]
      with ω he hr s i
    rw [hr i s]
    exact he (min s T) i
  have hv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A i (min s T) ω) (Icc 0 T) := by
    intro i
    filter_upwards [hAv i] with ω hv
    apply ne_top_of_le_ne_top hv
    apply eVariationOn.comp_le_of_monotoneOn (fun s ↦ A i s ω)
      (fun s ↦ min s T) ((monotone_id.min monotone_const).monotoneOn _)
    intro s hs
    exact ⟨bot_le,(min_le_right s T).trans hTH⟩
  have hI := finiteRowIto_boundedGradient hB hF T
    (fun i ↦ horizonRow hTH (f i)) c (fun i s ω ↦ A i (min s T) ω) Y
    hYe hc (fun i s ↦ hAm i (min s T))
    (fun i ↦ .of_forall fun ω ↦ ((hAc i ω).comp
      (continuous_id.min continuous_const)).continuousOn) hv hp (.of_forall hYc) hCY
  have hw (i : I) :
      rowWeight T (stateGradientProcess F Y i) (stateGradient_predictable hF hp i)
        (hCY i) (horizonRow hTH (f i))=
      horizonRow hTH (rowWeight H (stateGradientProcess F X i)
        (stateGradient_predictable hF (continuousPredictable ha hXc) i) (hC i) (f i)) := by
    apply horizon_weight hTH
    intro s hs ω
    simp only [stateGradientProcess,Y,min_eq_left hs]
  have hM : ∀ᵐ ω ∂μ, finiteStochasticTerm hB T hF hp hCY
      (fun i ↦ horizonRow hTH (f i)) ω=
      rowCont hB H (readRow H hF (continuousPredictable ha hXc) hC f) T ω := by
    filter_upwards [
      ae_all_iff.mpr (fun i ↦ rowCont_horizon hB hTH
        (rowWeight H (stateGradientProcess F X i)
          (stateGradient_predictable hF (continuousPredictable ha hXc) i) (hC i) (f i))),
      rowCont_sum hB H Finset.univ
        (fun i ↦ rowWeight H (stateGradientProcess F X i)
          (stateGradient_predictable hF (continuousPredictable ha hXc) i) (hC i) (f i))] with ω hr hs
    unfold finiteStochasticTerm
    simp only [hw,hr,min_self,readRow,hs]
  filter_upwards [hI,hM] with ω hi hm
  rw [hm] at hi
  simp only [Y,min_self,zero_min] at hi
  unfold readFinitePart
  linarith only [hi]

end
end MindFormal.A617Transaction

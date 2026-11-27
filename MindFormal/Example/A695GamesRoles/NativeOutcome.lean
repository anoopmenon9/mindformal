import MindFormal.Example.A695GamesRoles.NativeReturns
import MindFormal.Example.A695GamesRoles.NativeScores
import MindFormal.Tools.A695GamesRoles.FiniteEvent

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair RetainedCalendar
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {K : ℕ} {hK : 0 < K} {arm : Bool} {epsilon : ℝ} {he : 0 < epsilon}
    {r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB}

/-- Every assertion is about the constructed native experiment: four
focal acts, ten partner acts, focus, complete primary return and the
separately recorded prediction score. -/
structure NativeOutcome (L : r.Regulator) (ω : Ω) : Prop where
  focal : ∃ f0∈Icc (focalLower epsilon) (focalUpper epsilon),∀ j<4,
    ((complete L).observed.records (nativeHorizon epsilon he) ω 0 false).val.val j=
      (f0+freeTime epsilon j,Sum.inl (policyLabel arm))
  partner : ∀ k : Fin 10,∃ t∈Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2),
    ((complete L).observed.records (nativeHorizon epsilon he) ω 1 false).val.val k.val=
      (t,Sum.inl (phaseWinner arm k))
  focus : ∀ a,((complete L).observed.records (nativeHorizon epsilon he) ω a true).val.val 0=
    (0,Sum.inl (firstFocus a))
  returns : totalReturn r ω=(if arm then 10 else 4)+3*duration epsilon
  loss : pathLoss L ω=if arm then 3/16 else 1/100

theorem outcome_on_good (S : Scale epsilon) (L : r.Regulator)
    (hcarrier : 28/(K:ℝ) ≤ 1/1000000000) :
    ∀ᵐ ω∂μ,ω∈rawGood B (nativeHorizon epsilon he) epsilon → NativeOutcome L ω := by
  let H := nativeHorizon epsilon he
  have hrow := native_innovation_bound (complete L) he H (fun _ ↦ rfl)
  filter_upwards [sample_paths L H,hrow] with ω hs hr hg
  let P : ∀ a,SamplePath L ω a := fun a ↦ (hs a).some
  have hn : ∀ a,∀ t∈Icc 0 (horizon epsilon),∀ c,
      |(P a).sharp.driver t.toNNReal c| ≤ epsilon^11 := by
    intro a t ht c
    rw [(P a).driver]
    exact hr hg a t.toNNReal (by rw [← NNReal.coe_le_coe,Real.coe_toNNReal t ht.1]; exact ht.2) c
  obtain ⟨f0,hf0,hF⟩ := (P 0).focal_history S (hn 0)
  have hP := partner_native_history S (P 0) (P 1) (hn 0) (hn 1) hcarrier
  exact ⟨⟨f0,hf0,hF⟩,hP,fun a ↦ (P a).focus,
    history_total_return S hf0.2 hF hP,history_path_loss (P 0) hP⟩

/-- The measurable favorable event and its failure price are obtained
from original source excursions and the proved native history. -/
theorem outcome_probability (S : Scale epsilon) (L : r.Regulator)
    (hcarrier : 28/(K:ℝ) ≤ 1/1000000000) :
    ∃ good : Set Ω,MeasurableSet good ∧
      μ.real goodᶜ ≤ failure (nativeHorizon epsilon he) epsilon ∧
      ∀ ω∈good,NativeOutcome L ω := by
  obtain ⟨good,hm,hg,hp⟩ := finite_inner_event (rawGood B (nativeHorizon epsilon he) epsilon)
    (NativeOutcome L) (outcome_on_good S L hcarrier)
  exact ⟨good,hm,hp.trans (rawGood_failure (hB:=hB)
    (show 0<nativeHorizon epsilon he from by exact_mod_cast horizon_positive he) he),
    fun ω hω ↦ (hg ω hω).2⟩

include he in
theorem horizon_ge_one : (1:ℝ) ≤ horizon epsilon := by
  have hp := period_gt he
  norm_num [horizon,freeTime]
  linarith

theorem scaled_failure_bound :
    horizon epsilon*failure (nativeHorizon epsilon he) epsilon ≤ failurePrice epsilon := by
  have hh := mul_le_mul_of_nonneg_left
    (min_le_right (1:ℝ) (280*Real.exp (-1/(2*horizon epsilon*epsilon^2))))
    (horizon_positive he).le
  exact hh.trans (failure_price_bound he)

theorem failure_bound : failure (nativeHorizon epsilon he) epsilon ≤ failurePrice epsilon := by
  have hf : 0 ≤ failure (nativeHorizon epsilon he) epsilon :=
    le_min (by norm_num) (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  have hh := scaled_failure_bound (he:=he)
  nlinarith [horizon_ge_one (he:=he)]

theorem native_mean_errors (S : Scale epsilon) (L : r.Regulator)
    (hcarrier : 28/(K:ℝ) ≤ 1/1000000000) :
    |(∫ ω,totalReturn r ω∂μ)-((if arm then 10 else 4)+3*duration epsilon)| ≤
        56*failurePrice epsilon ∧
      |(∫ ω,pathLoss L ω∂μ)-(if arm then 3/16 else 1/100)| ≤ failurePrice epsilon := by
  obtain ⟨good,hm,hp,hs⟩ := outcome_probability S L hcarrier
  have hR := finite_mean_error (totalReturn_integrable r) hm
    (fun ω hω ↦ (hs ω hω).returns) (return_error_bound (r:=r))
  have hL := finite_mean_error (pathLoss_integrable L) hm
    (fun ω hω ↦ (hs ω hω).loss) (R:=1) (fun ω ↦ by
      have hb := pathLoss_bounds L ω
      cases arm <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        rw [abs_le] <;> constructor <;> linarith [hb.1,hb.2])
  constructor
  · have hh := mul_le_mul_of_nonneg_right hp
      (mul_nonneg (by norm_num : (0:ℝ)≤56) (horizon_positive he).le)
    have hb := scaled_failure_bound (he:=he)
    nlinarith [hR]
  · exact hL.trans (by simpa using hp.trans (failure_bound (he:=he)))

end
end MindFormal.A695GamesRoles.Learner

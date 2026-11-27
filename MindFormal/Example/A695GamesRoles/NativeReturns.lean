import MindFormal.Example.A695GamesRoles.PartnerHistory
import MindFormal.Example.A695GamesRoles.HistoryPayments
import MindFormal.Tools.StoppedPrimitive

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair RetainedCalendar
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {K : ℕ} {hK : 0 < K} {arm : Bool} {epsilon : ℝ} {he : 0 < epsilon}

def nativeNet (r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB)
    (t : ℝ) (ω : Ω) : ℝ :=
  reward K (r.rawInput t.toNNReal ω 0) 0-reward K (r.rawInput t.toNNReal ω 0) 1

/-- The declared finite score integrates actual primary benefit minus
actual primary cost through the last free-return window. -/
def totalReturn (r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB) (ω : Ω) : ℝ :=
  ∫ t in (0:ℝ)..horizon epsilon,nativeNet r t ω

variable (r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB)

omit [IsProbabilityMeasure μ] in
private theorem net_measure {u : ℝ≥0→Ω→Fin 7→ℝ}
    (hj : Measurable (Function.uncurry u)) :
    Measurable (fun p : ℝ×Ω ↦ reward K (u p.1.toNNReal p.2) 0-
      reward K (u p.1.toNNReal p.2) 1) := by
  have ht : Measurable (fun p : ℝ×Ω ↦ (p.1.toNNReal,p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hu : Measurable (fun p : ℝ×Ω ↦ u p.1.toNNReal p.2) :=
    hj.comp ht
  change Measurable (fun p : ℝ×Ω ↦ (K:ℝ)*u p.1.toNNReal p.2 5-
    (K:ℝ)*u p.1.toNNReal p.2 6)
  exact (((measurable_pi_apply 5).comp hu).const_mul (K:ℝ)).sub
    (((measurable_pi_apply 6).comp hu).const_mul (K:ℝ))

theorem nativeNet_measurable : Measurable (Function.uncurry (nativeNet r)) :=
  net_measure (measurable_progressive_joint (progressive_group_apply r.rawInput_progressive 0))

theorem totalReturn_measurable : Measurable (totalReturn r) := by
  change Measurable (fun ω ↦ ∫ t in (0:ℝ)..horizon epsilon,nativeNet r t ω)
  have hh := stoppedPrimitive_measurable (nativeNet_measurable r)
    (τ:=fun _ : Ω ↦ horizon epsilon) measurable_const (horizon epsilon)
  simpa only [min_self] using hh.measurable

theorem nativeNet_bound (t : ℝ) (ω : Ω) : |nativeNet r t ω| ≤ 28 := by
  have hb (b : Fin 2) : reward K (r.rawInput t.toNNReal ω 0) b∈Icc (0:ℝ) 28 := by
    rw [actual_stream t.toNNReal t.toNNReal le_rfl ω,word_reward K hK]
    exact delivered_bounds _ _ _ _ _
  rw [nativeNet,abs_le]
  constructor <;> linarith [(hb 0).1,(hb 0).2,(hb 1).1,(hb 1).2]

theorem totalReturn_bound (ω : Ω) : |totalReturn r ω| ≤ 28*horizon epsilon := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=horizon epsilon) (C:=28) (f:=fun t ↦ nativeNet r t ω)
    (fun t _ ↦ by simpa only [Real.norm_eq_abs] using nativeNet_bound r t ω)
  simpa only [totalReturn,Real.norm_eq_abs,sub_zero,abs_of_pos (horizon_positive he)] using hh

theorem totalReturn_integrable : Integrable (totalReturn r) μ :=
  Integrable.of_bound (totalReturn_measurable r).aestronglyMeasurable (28*horizon epsilon)
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using totalReturn_bound r ω)

variable [ℱ.IsRightContinuous] {r} {L : r.Regulator} {ω : Ω}

theorem history_total_return (S : Scale epsilon)
    {f0 : ℝ} (hf0 : f0≤focalUpper epsilon)
    (hF : ∀ j<4,((complete L).observed.records (nativeHorizon epsilon he) ω 0 false).val.val j=
      (f0+freeTime epsilon j,Sum.inl (policyLabel arm)))
    (hP : ∀ k : Fin 10,∃ t∈Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2),
      ((complete L).observed.records (nativeHorizon epsilon he) ω 1 false).val.val k.val=
        (t,Sum.inl (phaseWinner arm k))) :
    totalReturn r ω=(if arm then 10 else 4)+3*duration epsilon := by
  let H := nativeHorizon epsilon he
  let h : RawHist := fun a ↦ ((complete L).observed.records H ω a false).val
  have hstream : ∀ t∈Icc 0 (horizon epsilon),nativeNet r t ω=
      receipts epsilon t h 0-receipts epsilon t h 1 := by
    intro t ht
    change reward K (r.rawInput t.toNNReal ω 0) 0-reward K (r.rawInput t.toNNReal ω 0) 1=_
    rw [actual_stream t.toNNReal H (by rw [← NNReal.coe_le_coe,Real.coe_toNNReal t ht.1]; exact ht.2) ω,
      word_reward K hK,word_reward K hK]
    change receipts epsilon t.toNNReal (fun a ↦ actionPast (t.toNNReal:ℝ) (h a)) 0-
      receipts epsilon t.toNNReal (fun a ↦ actionPast (t.toNNReal:ℝ) (h a)) 1=_
    rw [Real.coe_toNNReal t ht.1,receipts_past S.half arm h hf0 hF hP t 0,
      receipts_past S.half arm h hf0 hF hP t 1]
  unfold totalReturn
  rw [intervalIntegral.integral_congr (fun t ht ↦ hstream t (by
      simpa only [uIcc_of_le (horizon_positive he).le] using ht)),
    intervalIntegral.integral_sub (receipt_integrable epsilon h 0 _ _)
      (receipt_integrable epsilon h 1 _ _),receipt_integral S.half h 0,receipt_integral S.half h 1]
  have hp := history_payments arm h hF hP
  linear_combination hp.1+duration epsilon*hp.2

include he in
theorem reference_return_bound : |(if arm then (10:ℝ) else 4)+3*duration epsilon| ≤
    horizon epsilon := by
  have hD := duration_positive he
  split_ifs <;> rw [abs_of_pos (by linarith)] <;> dsimp [horizon,freeTime,period] <;> linarith

omit [ℱ.IsRightContinuous] in
theorem return_error_bound (ω : Ω) :
    |totalReturn r ω-((if arm then 10 else 4)+3*duration epsilon)| ≤ 56*horizon epsilon := by
  have hh := abs_sub_le (totalReturn r ω) 0 ((if arm then (10:ℝ) else 4)+3*duration epsilon)
  simp only [sub_zero,zero_sub,abs_neg] at hh
  linarith [totalReturn_bound r ω,reference_return_bound (arm:=arm) (he:=he),horizon_positive he]

end
end MindFormal.A695GamesRoles.Learner

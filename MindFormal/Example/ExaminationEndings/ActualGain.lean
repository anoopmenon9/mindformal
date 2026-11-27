import MindFormal.Example.ExaminationEndings.OwnEvent
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Gain variation on the original history, caused by the first native
action's positive strict-past return. A nonconstant primitive gain alone
would not establish the result. No gain-dose equality is asserted. -/
namespace MindFormal.ExaminationEndings.EndingCandidate
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : EquationGround Ω Unit) (hP : CompletedEquationGround P)
  (early : Bool) (ω : Ω)

def residualRest (t : ℝ) (b : Fin 2) : ℝ :=
  let G := (experiment P hP early).supportHistory ω
  (small*(mindActivity (G.state t) 0-mindTrace (G.state t) 0 ())-
    mindTrace (G.state t) 0 ())*mindValue (G.state t) 0 b ()

theorem residualRest_continuous (b : Fin 2) :
    Continuous (fun t ↦ residualRest P hP early ω t b) := by
  dsimp [residualRest]
  exact ((continuous_const.mul (((continuous_apply _).comp
    ((experiment P hP early).supportHistory ω).state.continuous).sub
      ((continuous_apply _).comp ((experiment P hP early).supportHistory ω).state.continuous))).sub
    ((continuous_apply _).comp ((experiment P hP early).supportHistory ω).state.continuous)).mul
      ((continuous_apply _).comp ((experiment P hP early).supportHistory ω).state.continuous)

def gainAfter (t : ℝ) : ℝ := PageFamily.gain small
  (fun _ b ↦ |offeredDelivery early t+small/4+residualRest P hP early ω t b|)

theorem gainAfter_continuous : Continuous (gainAfter P hP early ω) := by
  have hc (b : Fin 2) : Continuous (fun t ↦
      |offeredDelivery early t+small/4+residualRest P hP early ω t b|) :=
    (((offeredDelivery_continuous early).add continuous_const).add
      (residualRest_continuous P hP early ω b)).abs
  have hn (t : ℝ) : 1+
      (|offeredDelivery early t+small/4+residualRest P hP early ω t 0|+
        |offeredDelivery early t+small/4+residualRest P hP early ω t 1|) ≠ 0 := by
    positivity
  exact continuous_const.mul (continuous_const.add
    (((hc 0).add (hc 1)).div (continuous_const.add ((hc 0).add (hc 1))) hn))

theorem actual_gain_after
    (hω : (experiment P hP early).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ((experiment P hP early).supportHistory ω).gain t = gainAfter P hP early ω t := by
  let G := (experiment P hP early).supportHistory ω
  change PageFamily.gain small
    (fun a b ↦ |assembledResidual G.data (G.input t) (G.state t) a b|) = _
  congr 1
  funext a b
  cases a
  have hr := (G.realPath t).property.2 0 ()
  change 0 ≤ mindTrace (G.state t) 0 () at hr
  have hd := ending_actual_delivery rate_pos rate_pos small_pos small_pos noise_pos
    P hP early ω hω ht.1.le b
  have hrn : endingReturn t = small/4 := by
    have h1 : ¬ (1:ℝ)<t := by linarith [ht.2]
    have h2 : ¬ (2:ℝ)<t := by linarith [ht.2]
    have h3 : ¬ (3:ℝ)<t := by linarith [ht.2]
    norm_num [endingReturn,Fin.sum_univ_succ,ht.1,h1,h2,h3,small]
  rw [hrn] at hd
  change mind.drift.reward (G.input t) b = offeredDelivery early t+small/4 at hd
  rw [reward] at hd
  change |assembledResidual mind.drift (G.input t) (G.state t) () b| = _
  rw [residual _ _ hr b, hd]
  rfl

theorem actual_input_zero
    (hω : (experiment P hP early).own.data.toPhysicalNoiseData.Good ω) :
    ((experiment P hP early).supportHistory ω).input 0 0 = 1/10 := by
  have hd := ending_actual_delivery rate_pos rate_pos small_pos small_pos noise_pos
    P hP early ω hω (t := 0) le_rfl 0
  change mind.drift.reward (((experiment P hP early).supportHistory ω).input 0) 0 = _ at hd
  rw [reward] at hd
  rw [hd]
  cases early <;> norm_num [endingReturn,Fin.sum_univ_succ,offeredDelivery,
    earlyDelivery,lateDelivery,delivery_bump_zero (t := 0) (by simp),
    delivery_bump_zero (t := -1) (by simp)]

/-- Both protocols have a genuinely changing endogenous gain on the
original own-noise history, despite arbitrarily small action sensitivity.
The continuous right-hand gain extension differs at zero because the
first act is absent from its own input and present strictly afterward. -/
theorem actual_gain_nonconstant
    (hω : (experiment P hP early).own.data.toPhysicalNoiseData.Good ω) :
    ∃ t ∈ Icc (0:ℝ) 3,
      ((experiment P hP early).supportHistory ω).gain t ≠
        ((experiment P hP early).supportHistory ω).gain 0 := by
  let G := (experiment P hP early).supportHistory ω
  by_contra hh
  push Not at hh
  have heq : EqOn (gainAfter P hP early ω) (fun _ ↦ G.gain 0) (Ioo (0:ℝ) 1) := by
    intro t ht
    rw [← actual_gain_after P hP early ω hω ht]
    exact hh t ⟨ht.1.le,by linarith [ht.2]⟩
  have he := heq.closure (gainAfter_continuous P hP early ω) continuous_const
  rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at he
  have hzero := he (by simp : (0:ℝ) ∈ Icc (0:ℝ) 1)
  have hi := actual_input_zero P hP early ω hω
  have hs : G.state 0 = endingStart.val := physicalGlobal_state_zero G
  have ho : offeredDelivery early 0 = 1/10 := by
    cases early <;> norm_num [offeredDelivery, earlyDelivery, lateDelivery,
      delivery_bump_zero (t := 0) (by simp), delivery_bump_zero (t := -1) (by simp)]
  have hr : ∀ b, residualRest P hP early ω 0 b = -1 := by
    intro b
    dsimp [residualRest]
    rw [hs]
    norm_num [endingStart, mindActivity, mindTrace, mindValue]
  have hd (b : Fin 2) : assembledResidual G.data (G.input 0) (G.state 0) () b = -(9/10:ℝ) := by
    change assembledResidual mind.drift (G.input 0) (G.state 0) () b = _
    have hp : 0 ≤ mindTrace (G.state 0) 0 () := (G.realPath 0).property.2 0 ()
    rw [residual _ _ hp b, hi, hs]
    norm_num [endingStart, mindActivity, mindTrace, mindValue]
  change gainAfter P hP early ω 0 = PageFamily.gain small
    (fun a b ↦ |assembledResidual G.data (G.input 0) (G.state 0) a b|) at hzero
  have ha : (fun a b ↦ |assembledResidual G.data (G.input 0) (G.state 0) a b|) =
      (fun _ _ ↦ (9/10:ℝ)) := by
    funext a b
    cases a
    rw [hd]
    norm_num
  rw [ha] at hzero
  norm_num [gainAfter, ho, hr, PageFamily.gain, Saturation.ratio, small] at hzero

end
end MindFormal.ExaminationEndings.EndingCandidate

import MindFormal.Example.ReceiptTiming.AcquisitionKernels
import MindFormal.Tools.ReceiptTiming.StableScalar

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

def trainingCoefficient (η t : ℝ) : ℝ :=
  η*trainingC t*(trainingX t-2*trainingC t)

def trainingValue (η K : ℝ) : ℝ → ℝ :=
  scalarSolution (trainingCoefficient η) (fun t ↦ η*trainingC t*K) 0

theorem trainingValue_deriv (η K t : ℝ) :
    HasDerivAt (trainingValue η K)
      (η*trainingC t*K+η*trainingC t*(trainingX t-2*trainingC t)*trainingValue η K t) t := by
  have hc : Continuous trainingC := by unfold trainingC; fun_prop
  have hx : Continuous trainingX := by unfold trainingX; fun_prop
  convert scalarSolution_deriv (trainingCoefficient η) (fun t ↦ η*trainingC t*K)
    (by unfold trainingCoefficient; fun_prop) (by fun_prop) 0 t using 1
  · rfl
  · dsimp [trainingValue,trainingCoefficient]
    ring

theorem trainingValue_limit {η : ℝ} (hη : 0<η) (K : ℝ) :
    Tendsto (trainingValue η K) atTop (𝓝 (5*K/2)) := by
  let μ := fun t ↦ η*trainingC t*(2*trainingC t-trainingX t)
  let F := fun t ↦ η*trainingC t*(K-(2*trainingC t-trainingX t)*(5*K/2))
  have hμ : Tendsto μ atTop (𝓝 (4*η/25)) := by
    convert (training_limits.2.const_mul η).mul
      ((training_limits.2.const_mul 2).sub training_limits.1) using 1
    congr 1
    ring
  have hF : Tendsto F atTop (𝓝 0) := by
    convert (training_limits.2.const_mul η).mul
      (tendsto_const_nhds.sub
        (((training_limits.2.const_mul 2).sub training_limits.1).mul_const (5*K/2)))
      using 1
    congr 1
    ring
  apply stable_scalar_limit (trainingValue η K) μ F (5*K/2) (2*η/25)
    (by positivity) _ _ hF
  · intro t
    convert trainingValue_deriv η K t using 1
    dsimp [μ,F]
    ring
  · exact ((tendsto_order.mp hμ).1 (2*η/25) (by linarith)).mono
      (fun _ ht ↦ ht.le)

theorem trainingValue_nonneg {η K t : ℝ} (hη : 0≤η) (hK : 0≤K) (ht : 0≤t) :
    0≤trainingValue η K t := by
  unfold trainingValue scalarSolution
  apply mul_nonneg (Real.exp_pos _).le
  simp only [zero_add]
  exact intervalIntegral.integral_nonneg ht (fun s hs ↦ by
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hη (trainingC_bounds hs.1).1) hK))

/-- Exact integrated squared presence after removal from an arbitrary finite
training state, rather than an assigned plateau. -/
def residualEnergy (x r t : ℝ) : ℝ :=
  r^2/2+r*x/2+x^2/4-
    ((r+x*t)^2/2+x*(r+x*t)/2+x^2/4)*Real.exp (-2*t)

theorem residualEnergy_deriv (x r t : ℝ) :
    HasDerivAt (residualEnergy x r) ((residualC x r t)^2) t := by
  have hp := (((((hasDerivAt_id t).const_mul x).const_add r).pow 2).div_const 2).add
    (((((hasDerivAt_id t).const_mul x).const_add r).const_mul x).div_const 2)
  have hh := (hp.add_const (x^2/4)).mul
    ((Real.hasDerivAt_exp (-2*t)).comp t ((hasDerivAt_id t).const_mul (-2:ℝ)))
  convert hh.const_sub (r^2/2+r*x/2+x^2/4) using 1
  · rfl
  · dsimp [residualC]
    rw [mul_pow,show Real.exp (-t)^2=Real.exp (-2*t) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    ring

theorem residualEnergy_integral (x r t : ℝ) :
    (∫ s in (0:ℝ)..t,(residualC x r s)^2)=residualEnergy x r t := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ residualEnergy_deriv x r s)
    (show IntervalIntegrable (fun s ↦ (residualC x r s)^2) volume 0 t from
      (by unfold residualC; fun_prop : Continuous (fun s ↦ (residualC x r s)^2)).intervalIntegrable
        _ _)
  convert hi using 1
  norm_num [residualEnergy]
  ring

theorem residualEnergy_limit (x r : ℝ) :
    Tendsto (residualEnergy x r) atTop (𝓝 (r^2/2+r*x/2+x^2/4)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop).const_mul_atTop
      (by norm_num : (0:ℝ)<2))
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop).const_mul_atTop
      (by norm_num : (0:ℝ)<2))
  have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop).const_mul_atTop
      (by norm_num : (0:ℝ)<2))
  have hz : Tendsto (fun t : ℝ ↦
      (r^2/2+r*x/2+x^2/4)*Real.exp (-(2*t))+
      (r*x/2+x^2/4)*((2*t)*Real.exp (-(2*t)))+
      (x^2/8)*((2*t)^2*Real.exp (-(2*t)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,id_eq,pow_one,mul_zero,zero_add] using
      ((he.const_mul (r^2/2+r*x/2+x^2/4)).add
        (h₁.const_mul (r*x/2+x^2/4))).add (h₂.const_mul (x^2/8))
  convert (tendsto_const_nhds (x:=r^2/2+r*x/2+x^2/4)).sub hz using 1
  · funext t
    simp only [residualEnergy,neg_mul]
    ring
  · simp

def finiteWashMultiplier (η x r t : ℝ) : ℝ :=
  Real.exp (η/2*((residualC x r t)^2-r^2)-η*residualEnergy x r t)

theorem finiteWash_limit (η x r : ℝ) :
    Tendsto (finiteWashMultiplier η x r) atTop
      (𝓝 (Real.exp (-η*(r^2+r*x/2+x^2/4)))) := by
  have hc : Tendsto (residualC x r) atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ ↦ (r+x*t)*Real.exp (-t)) atTop (𝓝 0)
    convert (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul r).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul x) using 1
    · funext t; simp only [pow_one]; ring
    · congr 1; ring
  have hh : Tendsto (fun t ↦ η/2*((residualC x r t)^2-r^2)-η*residualEnergy x r t)
      atTop (𝓝 (-η*(r^2+r*x/2+x^2/4))) := by
    convert ((hc.pow 2).sub_const (r^2) |>.const_mul (η/2)).sub
      ((residualEnergy_limit x r).const_mul η) using 1
    congr 1
    ring
  exact Real.continuous_exp.tendsto _ |>.comp hh

def trainedBankLimit (t : ℝ) : ℝ :=
  trainingValue 1 trainingReward t*
    Real.exp (-(trainingC t^2+trainingC t*trainingX t/2+trainingX t^2/4))

theorem trainedBankLimit_limit : Tendsto trainedBankLimit atTop (𝓝 1) := by
  have hx := training_limits.1
  have hc := training_limits.2
  have he : Tendsto (fun t ↦
      -(trainingC t^2+trainingC t*trainingX t/2+trainingX t^2/4)) atTop (𝓝 (-7/25)) := by
    convert (((hc.pow 2).add ((hc.mul hx).div_const 2)).add
      ((hx.pow 2).div_const 4)).neg using 1; norm_num
  convert (trainingValue_limit (by norm_num : (0:ℝ)<1) trainingReward).mul
    (Real.continuous_exp.tendsto _ |>.comp he) using 1
  · rfl
  · unfold trainingReward
    rw [show (5:ℝ)*(2/5*Real.exp (7/25))/2=Real.exp (7/25) by ring,
      ← Real.exp_add]
    norm_num

theorem exists_ten_multiple {P : ℝ → Prop} (hP : ∀ᶠ t in atTop,P t) :
    ∃ n : ℕ, 0<n ∧ P ((10:ℝ)*n) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hP
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (T/10))
  have hn0 : (0:ℝ)<n := lt_trans (by norm_num : (0:ℝ)<1)
    ((le_max_left _ _).trans_lt hn)
  refine ⟨n,by exact_mod_cast hn0,hT _ ?_⟩
  have hh := (le_max_right 1 (T/10)).trans_lt hn
  linarith

theorem residual_limits (x r : ℝ) :
    Tendsto (residualX x) atTop (𝓝 0) ∧ Tendsto (residualC x r) atTop (𝓝 0) := by
  constructor
  · change Tendsto (fun t : ℝ ↦ x*Real.exp (-t)) atTop (𝓝 0)
    simpa only [mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul x
  · change Tendsto (fun t : ℝ ↦ (r+x*t)*Real.exp (-t)) atTop (𝓝 0)
    convert (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul r).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul x) using 1
    · funext t; simp only [pow_one]; ring
    · congr 1; ring

theorem trainingX_bounds {t : ℝ} (ht : 0≤t) :
    0≤trainingX t ∧ trainingX t≤2/5 := by
  have he : Real.exp (-t)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := Real.exp_pos (-t)
  unfold trainingX
  constructor <;> nlinarith

/-- Choose b training first, then a finite washout. The final conjunct
controls every possible later a-training endpoint, before that length is
chosen. All starts here are the values actually reached by these ODE blocks. -/
theorem finite_b_acquisition {δ : ℝ} (hδ : 0<δ) :
    ∃ nb nw : ℕ, 0<nb ∧ 0<nw ∧
      let B := (10:ℝ)*nb
      let W := (10:ℝ)*nw
      let x := trainingX B
      let r := trainingC B
      |trainingValue 1 trainingReward B*finiteWashMultiplier 1 x r W-1|<δ ∧
      |residualX x W|<δ ∧ |residualC x r W|<δ ∧
      residualTail x r W<δ ∧
      ∀ H : ℝ, W≤H →
        (∫ t in W..H,|residualC x r t|+|residualX x t-residualC x r t|)<δ := by
  have hbank := (Metric.tendsto_nhds.mp trainedBankLimit_limit) (δ/2) (by positivity)
  obtain ⟨nb,hnb,hb⟩ := exists_ten_multiple hbank
  let B := (10:ℝ)*nb
  let x := trainingX B
  let r := trainingC B
  have hB : 0≤B := by dsimp [B]; positivity
  have hbankW : Tendsto
      (fun t ↦ trainingValue 1 trainingReward B*finiteWashMultiplier 1 x r t)
      atTop (𝓝 (trainedBankLimit B)) := by
    simpa only [trainedBankLimit,one_mul,neg_mul] using
      (finiteWash_limit 1 x r).const_mul (trainingValue 1 trainingReward B)
  have hclose := Metric.tendsto_nhds.mp hbankW (δ/2) (by positivity)
  have hx := Metric.tendsto_nhds.mp (residual_limits x r).1 δ hδ
  have hr := Metric.tendsto_nhds.mp (residual_limits x r).2 δ hδ
  have ht := (tendsto_order.mp (residualTail_limit x r)).2 δ hδ
  obtain ⟨nw,hnw,hw⟩ := exists_ten_multiple (hclose.and (hx.and (hr.and ht)))
  refine ⟨nb,nw,hnb,hnw,?_,?_,?_,hw.2.2.2,?_⟩
  · have hh := abs_add_le
      (trainingValue 1 trainingReward B*finiteWashMultiplier 1 x r ((10:ℝ)*nw)-
        trainedBankLimit B) (trainedBankLimit B-1)
    simp only [Real.dist_eq] at hb hw
    have he : trainingValue 1 trainingReward B*finiteWashMultiplier 1 x r ((10:ℝ)*nw)-1=
        (trainingValue 1 trainingReward B*finiteWashMultiplier 1 x r ((10:ℝ)*nw)-
          trainedBankLimit B)+(trainedBankLimit B-1) := by ring
    rw [he]
    exact hh.trans_lt (by linarith [hw.1])
  · simpa only [Real.dist_eq,sub_zero] using hw.2.1
  · simpa only [Real.dist_eq,sub_zero] using hw.2.2.1
  · intro H hH
    exact (residual_L1 (trainingX_bounds hB).1 (trainingC_bounds hB).1
      (by positivity) hH).trans_lt hw.2.2.2

theorem finite_a_training {δ : ℝ} (hδ : 0<δ) :
    ∃ na : ℕ, 0<na ∧
      |trainingX ((10:ℝ)*na)-2/5|<δ ∧
      |trainingC ((10:ℝ)*na)-2/5|<δ ∧
      |trainingValue 1 (8/25) ((10:ℝ)*na)-4/5|<δ := by
  have hv : Tendsto (trainingValue 1 (8/25)) atTop (𝓝 (4/5)) := by
    convert trainingValue_limit (by norm_num : (0:ℝ)<1) (8/25) using 1; norm_num
  obtain ⟨n,hn,h⟩ := exists_ten_multiple
    (((Metric.tendsto_nhds.mp training_limits.1) δ hδ).and
      (((Metric.tendsto_nhds.mp training_limits.2) δ hδ).and
        ((Metric.tendsto_nhds.mp hv) δ hδ)))
  exact ⟨n,hn,by simpa only [Real.dist_eq] using h⟩

end
end MindFormal.ReceiptTiming

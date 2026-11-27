import MindFormal.Example.ReceiptTiming.AcquisitionValues
import MindFormal.Tools.ReceiptTiming.HalfLineBound
import MindFormal.Tools.ReceiptTiming.ScalarVariation
import MindFormal.Tools.ReceiptTiming.KernelPerturbation
import MindFormal.Tools.ReceiptTiming.LinearSystem

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators

theorem trainingValue_uniform (η K : ℝ) (hη : 0<η) :
    ∃ B : ℝ,1≤B ∧ ∀ t : ℝ,0≤t → |trainingValue η K t|≤B :=
  convergent_halfLine_bound _
    (continuous_iff_continuousAt.mpr (fun t ↦ (trainingValue_deriv η K t).continuousAt))
    _ (trainingValue_limit hη K)

theorem residual_bounds {x r t : ℝ} (hx : 0≤x) (hxb : x≤2/5)
    (hr : 0≤r) (hrb : r≤2/5) (ht : 0≤t) :
    0≤residualX x t ∧ residualX x t≤2/5 ∧
      0≤residualC x r t ∧ residualC x r t≤2/5 := by
  have hep := (Real.exp_pos (-t)).le
  have he : Real.exp (-t)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) hep
  have heq : Real.exp t*Real.exp (-t)=1 := by rw [← Real.exp_add]; simp
  rw [heq] at hh
  have hcoef : r+x*t≤2/5*(1+t) := by nlinarith
  unfold residualX residualC
  refine ⟨mul_nonneg hx hep,?_,mul_nonneg (by positivity) hep,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left he hx]
  · have hm := mul_le_mul_of_nonneg_right hcoef hep
    nlinarith

theorem training_coefficient_integral (η s t : ℝ) :
    (∫ u in s..t,trainingCoefficient η u)=
      η/2*(trainingC t^2-trainingC s^2)-η*(∫ u in s..t,trainingC u^2) := by
  have hc : Continuous trainingC := by unfold trainingC; fun_prop
  have hx : Continuous trainingX := by unfold trainingX; fun_prop
  have hd (u : ℝ) : HasDerivAt (fun u ↦ η/2*trainingC u^2)
      (η*trainingC u*(trainingX u-trainingC u)) u := by
    convert ((trainingC_deriv u).pow 2).const_mul (η/2) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (show IntervalIntegrable (fun u ↦ η*trainingC u*(trainingX u-trainingC u))
      volume s t from (by fun_prop : Continuous
        (fun u ↦ η*trainingC u*(trainingX u-trainingC u))).intervalIntegrable _ _)
  have he : trainingCoefficient η=(fun u ↦
      η*trainingC u*(trainingX u-trainingC u))-(fun u ↦ η*trainingC u^2) := by
    funext u
    dsimp [trainingCoefficient]
    ring
  rw [he]
  change (∫ u in s..t,η*trainingC u*(trainingX u-trainingC u)-η*trainingC u^2)=_
  rw [intervalIntegral.integral_sub
    (f:=fun u ↦ η*trainingC u*(trainingX u-trainingC u))
    (g:=fun u ↦ η*trainingC u^2)
    ((by fun_prop : Continuous (fun u ↦ η*trainingC u*(trainingX u-trainingC u))).intervalIntegrable
      s t)
    ((by fun_prop : Continuous (fun u ↦ η*trainingC u^2)).intervalIntegrable s t)]
  rw [hi,intervalIntegral.integral_const_mul]
  ring

/-- The diagonal a propagator stays bounded for every later block length. -/
theorem training_kernel_bound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp ((∫ u in (0:ℝ)..t,trainingCoefficient 1 u)-
      (∫ u in (0:ℝ)..s,trainingCoefficient 1 u))≤Real.exp (4/25) := by
  have hc : Continuous (trainingCoefficient 1) := by
    unfold trainingCoefficient trainingX trainingC
    fun_prop
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)
  have he : (∫ u in (0:ℝ)..t,trainingCoefficient 1 u)-
      (∫ u in (0:ℝ)..s,trainingCoefficient 1 u)=
      ∫ u in s..t,trainingCoefficient 1 u := by linarith
  rw [he,training_coefficient_integral]
  apply le_trans (homogeneous_bound (by norm_num : (0:ℝ)≤1) hst trainingC
    (by rw [abs_of_nonneg (trainingC_bounds (hs.trans hst)).1]
        exact (trainingC_bounds (hs.trans hst)).2))
  apply Real.exp_le_exp.mpr
  norm_num

def twoContentDefect (Ca Cpa Cb Cpb K : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i=0 then Ca*(Cpb-Cb)*v 1
  else Cb*(Cpa-Ca)*v 0+Cb*(Cpb-Cb)*v 1+Cb*K

/-- Every off-diagonal and residual-source term is paid for. -/
theorem twoContentDefect_bound {Ca Cpa Cb Cpb K V : ℝ} (v : Fin 2 → ℝ)
    (ha : |Ca|≤1) (hpa : |Cpa-Ca|≤1) (hb : |Cb|≤1)
    (hK : 0≤K) (hV : 0≤V) (hv : ∀ i,|v i|≤V) (i : Fin 2) :
    |twoContentDefect Ca Cpa Cb Cpb K v i|≤
      (|Cb|+|Cpb|)*(2*V+K) := by
  have hk : 0≤|Cb|+|Cpb| := by positivity
  have hbk : |Cb|≤|Cb|+|Cpb| := le_add_of_nonneg_right (abs_nonneg _)
  have hsub : |Cpb-Cb|≤|Cb|+|Cpb| := by
    simpa only [add_comm] using abs_sub Cpb Cb
  have h0 : |Ca*(Cpb-Cb)*v 1|≤(|Cb|+|Cpb|)*V := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*(|Cb|+|Cpb|)*V := by gcongr; exact hv 1
      _ = _ := by ring
  have h10 : |Cb*(Cpa-Ca)*v 0|≤(|Cb|+|Cpb|)*V := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (|Cb|+|Cpb|)*1*V := by gcongr; exact hv 0
      _ = _ := by ring
  have h11 : |Cb*(Cpb-Cb)*v 1|≤(|Cb|+|Cpb|)*V := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*(|Cb|+|Cpb|)*V := by gcongr; exact hv 1
      _ = _ := by ring
  have hsrc : |Cb*K|≤(|Cb|+|Cpb|)*K := by
    rw [abs_mul,abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right hbk hK
  fin_cases i
  · norm_num only [twoContentDefect,Fin.isValue,Fin.mk_zero,ite_true]
    nlinarith [mul_nonneg hk hV,mul_nonneg hk hK]
  · norm_num only [twoContentDefect,Fin.isValue,Fin.reduceEq,ite_false]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith)

end
end MindFormal.ReceiptTiming

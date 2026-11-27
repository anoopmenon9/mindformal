import MindFormal.Example.ResponsiveSearch.Paths
import MindFormal.Example.TaskPreparations.Convolution

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Total activity and trace estimates for the SR17 loss switch. Every sum
retains all three contents, including the cue and the competing return. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- The sum of clipped normalized targets is at most one minus the floor. -/
theorem target_sum (J : Fin 3 → ℝ) (hJ : ∀ i, 0 ≤ J i) :
    ∑ i, normalizedTarget 1 (1/20) J i ≤ 19/20 := by
  have hp : 0 < pool 1 J := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hJ i)
    dsimp [pool]; linarith
  have hs : ∑ i, J i / pool 1 J ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_one hp).mpr (by dsimp [pool]; linarith)
  have hi (i) : J i / pool 1 J ≤ 1 := by
    apply (div_le_one hp).mpr
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hJ j) (Finset.mem_univ i)
    dsimp [pool]; linarith
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (show normalizedTarget 1 (1/20) J i ≤ (19/20)*(J i / pool 1 J) from by
      apply max_le
      · linarith [hi i]
      · exact mul_nonneg (by norm_num) (div_nonneg (hJ i) hp.le))
  rw [← Finset.mul_sum] at he
  linarith

/-- Finite linearity of the complete target convolution. -/
theorem convolution_sum (x : Fin 3 → ℝ) (T : Fin 3 → ℝ → ℝ) (t : ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 t) :
    ∑ i, expConv 1 (x i) (T i) t =
      expConv 1 (∑ i, x i) (fun s ↦ ∑ i, T i s) t := by
  have hi (i) : IntervalIntegrable (fun s ↦ Real.exp s*T i s) volume 0 t :=
    (hT i).continuousOn_mul (by fun_prop)
  simp only [expConv,one_mul,neg_one_mul]
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  congr 1
  rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hi i)]
  apply intervalIntegral.integral_congr
  intro s _
  exact (Finset.mul_sum _ _ _).symm

/-- The elementary constant-target formula, with no initial-value reset. -/
theorem convolution_constant (x c t : ℝ) :
    expConv 1 x (fun _ ↦ c) t = x*Real.exp (-t)+c*(1-Real.exp (-t)) := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  have he := expKernel_integral (ν := (1:ℝ)) (by norm_num) t
  norm_num only [one_mul,neg_one_mul] at he ⊢
  rw [he]
  ring

/-- A linear forcing below the total actual activity gives an explicit
lower trace comparison, proved from its derivative and original initial value. -/
theorem convolution_linear (t : ℝ) (ht : 0 ≤ t) :
    expConv 1 (3/5) (fun s ↦ 457/500-(23/25)*s) t =
      917/500-(617/500)*Real.exp (-t)-(23/25)*t := by
  have hd (s : ℝ) : HasDerivAt
      (fun s : ℝ ↦ 917/500-(617/500)*Real.exp (-s)-(23/25)*s)
      ((457/500-(23/25)*s)-(917/500-(617/500)*Real.exp (-s)-(23/25)*s)) s := by
    convert (((((hasDerivAt_id s).neg).exp).const_mul (617/500)).const_sub
      (917/500)).sub ((hasDerivAt_id s).const_mul (23/25)) using 1
    · funext z; simp only [Pi.sub_apply,Pi.neg_apply,id_eq]
    · simp only [Pi.neg_apply,id_eq]
      ring
  have hh := TaskPreparations.reference_convolution _ _ (by fun_prop) hd ht
  norm_num only [neg_zero,Real.exp_zero,mul_one,mul_zero,sub_zero] at hh
  convert hh.symm using 1

variable (R : PhysicalGlobalData 3 2 Unit Unit) (χ : ℝ) (a : ℚ)
    (hdata : R.data = (mind χ a).drift) (hs : R.state 0 = (start (4/5)).val)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |R.driver t.toNNReal c| ≤ 1/1000)

include hdata hs hn in
/-- The complete actual activity sum stays below .956 and above its
entering mass minus decay and all three innovation allowances. -/
theorem activity_mass (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    457/500-(23/25)*t ≤ ∑ i, mindActivity (R.state t) i ∧
    ∑ i, mindActivity (R.state t) i ≤ 239/250 := by
  have hν : R.data.activity.ν = 1 := by
    rw [hdata]; norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  have hx0 : ∑ i, mindActivity (R.state 0) i = (23/25:ℝ) := by
    rw [hs]; norm_num [start,mindActivity,Fin.sum_univ_succ]
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    activity_lower R χ a (4/5) hdata hs hn t ht i
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hstartsum : ∑ i, mindActivity (start (4/5)).val i = (23/25:ℝ) := by
    norm_num [start,mindActivity,Fin.sum_univ_succ]
  rw [hstartsum] at hl
  refine ⟨by linarith [Real.add_one_le_exp (-t)],?_⟩
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (abs_le.mp (R.activity_near_targetConv i (fun s hs ↦ hn s hs _) t ht)).2
  have hTid := convolution_sum (fun i ↦ mindActivity (R.state 0) i)
    R.target t (fun i ↦ R.target_integrable i ht.1)
  have hTbound (s : ℝ) : ∑ i, R.target i s ≤ (19/20:ℝ) := by
    have hh := target_sum (assembledInputs R.data (R.input s) (R.pulse s) (R.state s))
      (fun i ↦ R.data.transform.nonneg _)
    simpa only [PhysicalGlobalData.target,hdata,mind,EquationInstance.drift,
      RationalMind.toInstance,data,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using hh
  have hm := (expConv_bounds (ν := 1) (x₀ := ∑ i, mindActivity (R.state 0) i)
    (T := fun s ↦ ∑ i, R.target i s) (M := 19/20) (by norm_num) ht.1
    (by rw [hx0]; norm_num)
    (IntervalIntegrable.sum Finset.univ (fun i _ ↦ R.target_integrable i ht.1))
    (fun s _ ↦ Finset.sum_nonneg fun i _ ↦ (R.target_bounds i s).1)
    (fun s _ ↦ hTbound s)).2
  rw [← hTid,hx0] at hm
  norm_num at hm
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,PhysicalGlobalData.targetConv,hν] at hu
  linarith

include hdata in
/-- D4 gives the trace sum's exact convolution of the evolving activity sum. -/
theorem trace_mass_convolution (t : ℝ) (ht : 0 ≤ t) :
    ∑ i, mindTrace (R.state t) i () =
      expConv 1 (∑ i, mindTrace (R.state 0) i ())
        (fun s ↦ ∑ i, mindActivity (R.state s) i) t := by
  have hrate : R.data.rate () = 1 := by
    rw [hdata]; norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  have he (i : Fin 3) : mindTrace (R.state t) i () =
      expConv 1 (mindTrace (R.state 0) i ()) (fun s ↦ mindActivity (R.state s) i) t := by
    have hr : Continuous (fun s ↦ mindTrace (R.state s) i ()) :=
      (continuous_apply _).comp R.state.continuous
    have hx : Continuous (fun s ↦ mindActivity (R.state s) i) :=
      (continuous_apply _).comp R.state.continuous
    have hh := damped_history (ν := 1) (by norm_num) ht
      (fun s ↦ mindTrace (R.state s) i ()) (fun _ ↦ 0)
      (fun s ↦ mindActivity (R.state s) i) hr.continuousOn continuous_const.continuousOn
      rfl (hx.intervalIntegrable _ _) (by
        intro u v hu huv _
        have hi := physicalGlobal_increment R (.inr (.inr (.inr (i,())))) rfl hu huv
        have hz (w : ℝ) : R.driver w.toNNReal (.inr (.inr (.inr (i,())))) = 0 :=
          R.driver_trace w.toNNReal i ()
        rw [hz,hz] at hi
        simpa only [assembledDrift,Sum.elim_inr,hrate,one_mul,mindTrace,
          sub_self,add_zero] using hi)
    simpa using hh
  simp_rw [he]
  exact convolution_sum _ _ t (fun i ↦
    ((continuous_apply _).comp R.state.continuous).intervalIntegrable _ _)

include hdata hs hn in
/-- Both D4 bounds retain the entering trace mass .6. -/
theorem trace_mass (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    917/500-(617/500)*Real.exp (-t)-(23/25)*t ≤ ∑ i, mindTrace (R.state t) i () ∧
    ∑ i, mindTrace (R.state t) i () ≤
      (3/5)*Real.exp (-t)+(239/250)*(1-Real.exp (-t)) := by
  rw [trace_mass_convolution R χ a hdata t ht.1]
  have hr0 : ∑ i, mindTrace (R.state 0) i () = (3/5:ℝ) := by
    rw [hs]; norm_num [start,mindTrace,Fin.sum_univ_succ]
  rw [hr0]
  have hi : IntervalIntegrable (fun s ↦ ∑ i, mindActivity (R.state s) i) volume 0 t :=
    by
      have hc : Continuous (fun s ↦ ∑ i, mindActivity (R.state s) i) := by
        apply continuous_finsetSum
        intro i _
        exact (continuous_apply _).comp R.state.continuous
      exact hc.intervalIntegrable 0 t
  constructor
  · rw [← convolution_linear t ht.1]
    exact expConv_mono (by norm_num) ht.1 le_rfl
      ((by fun_prop : Continuous (fun s : ℝ ↦ 457/500-(23/25)*s)).intervalIntegrable _ _) hi
      (fun s hs' ↦ (activity_mass R χ a hdata hs hn s ⟨hs'.1,hs'.2.trans ht.2⟩).1)
  · rw [← convolution_constant]
    exact expConv_mono (by norm_num) ht.1 le_rfl hi intervalIntegrable_const
      (fun s hs' ↦ (activity_mass R χ a hdata hs hn s ⟨hs'.1,hs'.2.trans ht.2⟩).2)

end
end MindFormal.ResponsiveSearch

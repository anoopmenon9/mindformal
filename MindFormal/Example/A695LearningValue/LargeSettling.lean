import MindFormal.Example.A695LearningValue.LargeTransition

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory Filter ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def settledAt : ℝ := switchTime + 2

theorem settledAt_pos : 0 < settledAt := by
  dsimp [settledAt]
  linarith [switchTime_ge_two]

def contrast (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0) (t : ℝ) : ℝ :=
  v eps winner a winner t-v eps winner a other t

def bankSum (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) : ℝ :=
  v eps winner a 0 t+v eps winner a 1 t

theorem bankSum_continuous (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    Continuous (bankSum eps winner a) :=
  (v_continuous eps winner a 0).add (v_continuous eps winner a 1)

theorem capSlope_settled (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : settledAt ≤ t) (i : Fin 2) : capSlope (r eps winner a i t) = 0 :=
  (saturated eps winner a ha ht i).2

theorem cap_settled (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : settledAt ≤ t) (i : Fin 2) : cap (r eps winner a i t) = 1/10 :=
  (saturated eps winner a ha ht i).1

theorem residual_settled (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : settledAt ≤ t) :
    residual eps winner a t = 1-bankSum eps winner a t/10 := by
  simp only [residual,creditRate,capSlope_settled eps winner a ha ht,zero_mul,
    cap_settled eps winner a ha ht,Fin.sum_univ_two,bankSum]
  ring

theorem vd_settled (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : settledAt ≤ t) (i : Fin 2) :
    vd eps winner a i t = (1 / 100000)*(1-bankSum eps winner a t/10) := by
  rw [vd,cap_settled eps winner a ha ht,residual_settled eps winner a ha ht]
  ring

theorem contrast_settled (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) {t : ℝ} (ht : settledAt ≤ t) :
    contrast eps winner other a t = contrast eps winner other a settledAt := by
  have hw := v_increment eps winner a winner settledAt_pos.le ht
  have ho := v_increment eps winner a other settledAt_pos.le ht
  have he : (∫ s in settledAt..t,vd eps winner a winner s) =
      ∫ s in settledAt..t,vd eps winner a other s := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    rw [vd_settled eps winner a ha hs.1.le,vd_settled eps winner a ha hs.1.le]
  dsimp only [contrast]
  linarith

theorem bankSum_solution (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) {t : ℝ} (ht : settledAt ≤ t) :
    bankSum eps winner a t =
      10+(bankSum eps winner a settledAt-10)*Real.exp (-(t-settledAt)/500000) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp ((s-settledAt)/500000)*(bankSum eps winner a s-10)
  have hc : Continuous f := by
    exact (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).div_const 500000)).mul
      ((bankSum_continuous eps winner a).sub continuous_const)
  have hd (s : ℝ) (hs : s ∈ Ico settledAt t) : HasDerivWithinAt f 0 (Ici s) s := by
    have hs0 : 0 < s := by linarith [hs.1,settledAt_pos]
    have hv := (v_derivative eps winner a 0 hs0).add (v_derivative eps winner a 1 hs0)
    have he := (((hasDerivAt_id s).sub_const settledAt).div_const 500000).exp
    apply HasDerivAt.hasDerivWithinAt
    convert he.mul (hv.sub_const 10) using 1
    · rfl
    · rw [vd_settled eps winner a ha hs.1,vd_settled eps winner a ha hs.1]
      simp only [id_eq,bankSum,Pi.add_apply]
      ring
  have hh := constant_of_has_deriv_right_zero hc.continuousOn hd t ⟨ht,le_rfl⟩
  have hn := Real.exp_ne_zero ((t-settledAt)/500000)
  have he : Real.exp (-(t-settledAt)/500000) = (Real.exp ((t-settledAt)/500000))⁻¹ := by
    rw [show -(t-settledAt)/500000 = -((t-settledAt)/500000) by ring,Real.exp_neg]
  dsimp [f] at hh
  norm_num only [sub_self,zero_div,Real.exp_zero,one_mul] at hh
  rw [he]
  field_simp
  nlinarith

theorem bankSum_limit (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1) :
    Tendsto (bankSum eps winner a) atTop (𝓝 10) := by
  have hl : Tendsto (fun t : ℝ ↦ -(t-settledAt)/500000) atTop atBot := by
    convert (tendsto_id.const_mul_atTop_of_neg
      (by norm_num : (-1 / 500000 : ℝ) < 0)).atBot_add
      (tendsto_const_nhds (x := (settledAt / 500000 : ℝ))) using 1
    ext t
    simp only [id_eq]
    ring
  have he := (Real.tendsto_exp_atBot.comp hl).const_mul (bankSum eps winner a settledAt-10)
  have hh : Tendsto (fun t : ℝ ↦ 10+(bankSum eps winner a settledAt-10)*
      Real.exp (-(t-settledAt)/500000)) atTop (𝓝 10) := by
    simpa only [mul_zero,add_zero,Function.comp_def] using
      (tendsto_const_nhds (x := (10 : ℝ))).add he
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (settledAt : ℝ)] with t ht
  exact (bankSum_solution eps winner a ha ht).symm

theorem bankSum_pair (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0) (hne : other ≠ winner)
    (t : ℝ) : bankSum eps winner a t = v eps winner a winner t+v eps winner a other t := by
  fin_cases winner <;> fin_cases other <;> simp_all [bankSum,add_comm]

theorem value_limits (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hne : other ≠ winner) :
    Tendsto (v eps winner a winner) atTop (𝓝 (5+contrast eps winner other a settledAt/2)) ∧
      Tendsto (v eps winner a other) atTop (𝓝 (5-contrast eps winner other a settledAt/2)) := by
  have hs := bankSum_limit eps winner a ha
  have hew : (v eps winner a winner) =ᶠ[atTop]
      (fun t ↦ (bankSum eps winner a t+contrast eps winner other a settledAt)/2) := by
    filter_upwards [eventually_ge_atTop (settledAt : ℝ)] with t ht
    have hh := contrast_settled eps winner other a ha ht
    rw [bankSum_pair eps winner other a hne]
    dsimp only [contrast] at hh ⊢
    linarith
  have heo : (v eps winner a other) =ᶠ[atTop]
      (fun t ↦ (bankSum eps winner a t-contrast eps winner other a settledAt)/2) := by
    filter_upwards [eventually_ge_atTop (settledAt : ℝ)] with t ht
    have hh := contrast_settled eps winner other a ha ht
    rw [bankSum_pair eps winner other a hne]
    dsimp only [contrast] at hh ⊢
    linarith
  constructor
  · convert ((hs.add_const (contrast eps winner other a settledAt)).div_const 2).congr'
      hew.symm using 1
    congr 1
    ring
  · convert ((hs.sub_const (contrast eps winner other a settledAt)).div_const 2).congr'
      heo.symm using 1
    congr 1
    ring

end
end MindFormal.A695LearningValue.Large

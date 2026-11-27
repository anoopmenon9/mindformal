import MindFormal.Run.ScoreCorridor
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

/-- Integrating the actual target convolution bounds the accumulated
reflected activity on any subinterval. Both comparisons use the same
original innovation, including its path before the cut. -/
theorem activity_integral_bound {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ) (i : Fin N) {a t b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t)
    (hb : ∀ u ∈ Icc 0 t, |R.driver u.toNNReal (.inr (.inl i))| ≤ b) :
    (∫ u in a..t, mindActivity (R.state u) i) ≤
      (mindActivity (R.state a) i+2*b)/R.data.activity.ν+
        (∫ u in a..t, R.target i u)+2*b*(t-a) := by
  have ht := ha.trans hat
  let m := R.targetConv i
  obtain ⟨hac, heq⟩ := expConv_integral (ν := R.data.activity.ν)
    (x₀ := mindActivity (R.state 0) i) ht (R.target_integrable i ht)
  have hsub : uIcc a t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hat,uIcc_of_le ht]
    exact Icc_subset_Icc ha le_rfl
  have hmi : IntervalIntegrable m volume a t :=
    (hac.mono hsub).continuousOn.intervalIntegrable
  have hTi : IntervalIntegrable (R.target i) volume a t :=
    (R.target_integrable i ht).mono_set hsub
  have hx : Continuous (fun u ↦ mindActivity (R.state u) i) :=
    (continuous_apply _).comp R.state.continuous
  have hnear := R.activity_near_targetConv i hb
  have hFi : IntervalIntegrable (fun u ↦ m u+2*b) volume a t :=
    hmi.add intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hat
    (hx.intervalIntegrable a t) hFi (by
      intro u hu
      have hh := (abs_le.mp (hnear u ⟨ha.trans hu.1,hu.2⟩)).2
      change mindActivity (R.state u) i-m u ≤ 2*b at hh
      linarith)
  have hm0 : 0 ≤ m t := by
    dsimp only [m,PhysicalGlobalData.targetConv,expConv]
    apply mul_nonneg (Real.exp_pos _).le
    have hI : 0 ≤ ∫ u in (0 : ℝ)..t, Real.exp (R.data.activity.ν*u)*R.target i u :=
      intervalIntegral.integral_nonneg ht (fun u _ ↦
        mul_nonneg (Real.exp_pos _).le (R.target_bounds i u).1)
    exact add_nonneg ((R.realPath 0).property.1 i)
      (mul_nonneg R.data.activity.ν_pos.le hI)
  have he := heq a t ha hat le_rfl
  change m t-m a = ∫ u in a..t,R.data.activity.ν*(R.target i u-m u) at he
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hTi hmi] at he
  have hma : m a ≤ mindActivity (R.state a) i+2*b := by
    have hh := (abs_le.mp (hnear a ⟨ha,hat⟩)).1
    change -(2*b) ≤ mindActivity (R.state a) i-m a at hh
    linarith
  have hIm : (∫ u in a..t,m u) ≤
      (mindActivity (R.state a) i+2*b)/R.data.activity.ν+(∫ u in a..t,R.target i u) := by
    have hcancel : ((mindActivity (R.state a) i+2*b)/R.data.activity.ν)*
        R.data.activity.ν = mindActivity (R.state a) i+2*b :=
      div_mul_cancel₀ _ R.data.activity.ν_pos.ne'
    nlinarith [R.data.activity.ν_pos]
  rw [intervalIntegral.integral_add hmi intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at hmono
  linarith

end
end MindFormal.RetellingSeparation

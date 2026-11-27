import MindFormal.Run.RestartedActivity
import MindFormal.Tools.ReflectedOU.IntegratingFactor
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem zero_target_restart_tight (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hb : 0 ≤ b)
    (hT : ∀ u ∈ Ioc a t, R.target i u = 0)
    (hξ : ∀ u ∈ Icc a t, |R.driver u.toNNReal (.inr (.inl i))| ≤ b) :
    mindActivity (R.state t) i ≤ mindActivity (R.state a) i*
      Real.exp (-R.data.activity.ν*(t-a))+4*b := by
  have hinc (u : ℝ) (hu : u ∈ Icc a t) :
      |R.driver u.toNNReal (.inr (.inl i))-R.driver a.toNNReal (.inr (.inl i))| ≤ 2*b :=
    (abs_sub _ _).trans (by linarith [hξ u hu,hξ a ⟨le_rfl,hat⟩])
  have he := R.activity_from_bounds i ha hat (lo:=0) (hi:=0)
    (by norm_num) (by norm_num) le_rfl (show 0 ≤ 2*b by positivity)
    (fun u hu ↦ by rw [hT u hu]; exact ⟨le_rfl,le_rfl⟩) hinc
  simp only [referenceActivity,sub_zero,zero_add] at he
  linarith [he.2]

/-- An actual zero-target interval, including its original driver after a cut.
The stronger installed comparison leaves room for the paper's 8b allowance. -/
theorem zero_target_restart (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hb : 0 ≤ b)
    (hT : ∀ u ∈ Ioc a t, R.target i u = 0)
    (hξ : ∀ u ∈ Icc a t, |R.driver u.toNNReal (.inr (.inl i))| ≤ b) :
    mindActivity (R.state t) i ≤ mindActivity (R.state a) i*
      Real.exp (-R.data.activity.ν*(t-a))+8*b := by
  have hinc (u : ℝ) (hu : u ∈ Icc a t) :
      |R.driver u.toNNReal (.inr (.inl i))-R.driver a.toNNReal (.inr (.inl i))| ≤ 2*b :=
    (abs_sub _ _).trans (by linarith [hξ u hu,hξ a ⟨le_rfl,hat⟩])
  have he := R.activity_from_bounds i ha hat (lo := 0) (hi := 0)
    (by norm_num) (by norm_num) le_rfl (show 0 ≤ 2*b by positivity)
    (fun u hu ↦ by rw [hT u hu]; exact ⟨le_rfl,le_rfl⟩) hinc
  simp only [referenceActivity,sub_zero,zero_add] at he
  linarith [he.2]

theorem zero_target_integral (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hb : 0 ≤ b)
    (hT : ∀ u ∈ Ioc a t, R.target i u = 0)
    (hξ : ∀ u ∈ Icc a t, |R.driver u.toNNReal (.inr (.inl i))| ≤ b) :
    (∫ u in a..t, mindActivity (R.state u) i) ≤
      mindActivity (R.state a) i/R.data.activity.ν+8*b*(t-a) := by
  have hc : Continuous (fun u ↦ mindActivity (R.state u) i) :=
    (continuous_apply _).comp R.state.continuous
  have hd : Continuous (fun u ↦ mindActivity (R.state a) i*
      Real.exp (-R.data.activity.ν*(u-a))+8*b) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hat (hc.intervalIntegrable a t)
    (hd.intervalIntegrable _ _) (fun u hu ↦
      zero_target_restart R i ha hu.1 hb
        (fun v hv ↦ hT v ⟨hv.1,hv.2.trans hu.2⟩)
        (fun v hv ↦ hξ v ⟨hv.1,hv.2.trans hu.2⟩))
  have hval : (∫ u in a..t, Real.exp (-R.data.activity.ν*(u-a))) =
      (1-Real.exp (-R.data.activity.ν*(t-a)))/R.data.activity.ν := by
    have he := ReflectedOU.decay_integral R.data.activity.ν a t
    rw [intervalIntegral.integral_const_mul] at he
    have he' : (∫ u in a..t, Real.exp (-R.data.activity.ν*(u-a))) =
        Real.exp (R.data.activity.ν*a)*(∫ u in a..t, Real.exp (-R.data.activity.ν*u)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he']
    apply (eq_div_iff R.data.activity.ν_pos.ne').mpr
    have hcancel : Real.exp (R.data.activity.ν*a)*Real.exp (-R.data.activity.ν*a)=1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have htail : Real.exp (R.data.activity.ν*a)*Real.exp (-R.data.activity.ν*t)=
        Real.exp (-R.data.activity.ν*(t-a)) := by rw [← Real.exp_add]; congr 1; ring
    calc
      _ = Real.exp (R.data.activity.ν*a)*
          (R.data.activity.ν*(∫ u in a..t, Real.exp (-R.data.activity.ν*u))) := by ring
      _ = _ := by rw [he,mul_sub,hcancel,htail]
  have hdecay : IntervalIntegrable (fun u ↦ mindActivity (R.state a) i*
      Real.exp (-R.data.activity.ν*(u-a))) volume a t :=
    (by fun_prop : Continuous (fun u : ℝ ↦ mindActivity (R.state a) i*
      Real.exp (-R.data.activity.ν*(u-a)))).intervalIntegrable a t
  rw [intervalIntegral.integral_add hdecay intervalIntegrable_const,
    intervalIntegral.integral_const_mul,hval,intervalIntegral.integral_const] at hmono
  have hx : 0 ≤ mindActivity (R.state a) i := ((R.realPath a).property.1 i)
  have hv := R.data.activity.ν_pos
  have hnn := Real.exp_pos (-R.data.activity.ν*(t-a))
  have hdiv : (1-Real.exp (-R.data.activity.ν*(t-a)))/R.data.activity.ν ≤
      1/R.data.activity.ν := (div_le_div_iff_of_pos_right hv).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hdiv hx
  simp only [mul_one_div] at hmul
  simp only [smul_eq_mul] at hmono
  linarith

end
end MindFormal.RetellingSeparation

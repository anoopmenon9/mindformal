import MindFormal.Run.CountableContinuationRepair.SharpNative

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Direct
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal Topology BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The original zero-innovation D4 row determines its stable convolution.
No activity, relation or value innovation is removed. -/
theorem sharp_trace_expConv (G : SharpPath N n T Λ) (i : Fin N) (l : Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state t) i l = expConv (G.data.rate l)
      (mindTrace (G.state 0) i l) (fun s ↦ mindActivity (G.state s) i) t := by
  let r : ℝ → ℝ := fun s ↦ mindTrace (G.state s) i l
  let x : ℝ → ℝ := fun s ↦ mindActivity (G.state s) i
  let lr := G.data.rate l
  have hr : Continuous r := (continuous_apply _).comp G.state.continuous
  have hx : Continuous x := (continuous_apply _).comp G.state.continuous
  have hw : ∀ s ∈ Icc 0 t, r s = r 0 +
      (∫ u in (0 : ℝ)..s, lr*x u-lr*r u) + (fun _ ↦ (0 : ℝ)) s := by
    intro s hs
    have hi := G.increment (.inr (.inr (.inr (i,l)))) rfl le_rfl hs.1
    have hd0 (u : ℝ) : G.driver u.toNNReal (.inr (.inr (.inr (i,l)))) = 0 :=
      G.driver_trace u.toNNReal i l
    rw [hd0, hd0] at hi
    simp only [assembledDrift, Sum.elim_inr, sub_self, add_zero] at hi
    change r s - r 0 = ∫ u in (0 : ℝ)..s, lr * (x u-r u) at hi
    rw [show (fun u ↦ lr*x u-lr*r u) = (fun u ↦ lr*(x u-r u)) by
      funext u; ring]
    linarith
  have hv := linear_variation ht r (fun _ ↦ 0) (fun _ ↦ lr)
    (fun s ↦ lr*x s) intervalIntegrable_const ((continuous_const.mul hx).intervalIntegrable _ _)
    hr continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hv
  change r t = expConv lr (r 0) x t
  rw [hv, expConv_eq, mul_add, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  · congr 2
    ring
  · apply intervalIntegral.integral_congr
    intro s _
    change Real.exp (-(t*lr))*(Real.exp (s*lr)*(lr*x s)) = _
    dsimp only
    rw [show -lr*(t-s) = -(t*lr)+s*lr by ring, Real.exp_add]
    ring

/-- The complete target bound gives a linear-in-time convolution bound
from zero activity. This bound holds for arbitrary returned inputs and focus. -/
theorem native_target_convolution (G : SharpPath N n T Λ) (i : Fin N)
    (hzero : mindActivity (G.state 0) i = 0) {t : ℝ} (ht : 0 ≤ t) :
    G.targetConv i t ≤ G.data.activity.ν*(1-G.data.activity.g)*t := by
  have hi := G.target_integrable i ht
  have hb : (∫ s in (0:ℝ)..t,
      Real.exp (-G.data.activity.ν*(t-s))*G.target i s) ≤
      ∫ _s in (0:ℝ)..t, (1-G.data.activity.g) := by
    apply intervalIntegral.integral_mono_on ht
      (hi.continuousOn_mul (by fun_prop)) intervalIntegrable_const
    intro s hs
    have hex : Real.exp (-G.data.activity.ν*(t-s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by simpa only [neg_mul] using
        (neg_nonpos.mpr (mul_nonneg G.data.activity.ν_pos.le (sub_nonneg.mpr hs.2))))
    exact (mul_le_mul_of_nonneg_right hex (G.target_bounds i s).1).trans
      (by simpa using (G.target_bounds i s).2.le)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  unfold SharpPath.targetConv
  rw [expConv_eq, hzero, mul_zero, zero_add]
  exact (mul_le_mul_of_nonneg_left hb G.data.activity.ν_pos.le).trans_eq (by ring)

/-- A sharper activity bound than X_H is available from the saved
reflection comparison. It still implies exactly the displayed source bound. -/
theorem native_activity_bound (G : SharpPath N n T Λ)
    {H z : ℝ} (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hzero : ∀ i, mindActivity (G.state 0) i = 0)
    (noise : ∀ s ∈ Icc 0 H, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ z) :
    ∀ t ∈ Icc 0 H, ∀ i, 0 ≤ mindActivity (G.state t) i ∧
      mindActivity (G.state t) i ≤
        2*(G.data.activity.ν*(1-G.data.activity.g)*H+z)*Real.exp (2*G.data.activity.ν*H) := by
  have hM : 0 ≤ 1-G.data.activity.g := sub_nonneg.mpr G.data.activity.g_lt_one.le
  have hnu := G.data.activity.ν_pos
  have ha : 0 ≤ G.data.activity.ν*(1-G.data.activity.g)*H := by positivity
  have he : 1 ≤ Real.exp (2*G.data.activity.ν*H) := Real.one_le_exp_iff.mpr (by positivity)
  intro t ht i
  refine ⟨(G.physical t).1 i, ?_⟩
  have hn := G.activity_near_targetConv i (fun s hs ↦ noise s hs i) t ht
  have hc := native_target_convolution G i (hzero i) ht.1
  have hm := mul_le_mul_of_nonneg_left ht.2
    (mul_nonneg G.data.activity.ν_pos.le hM)
  have hp : mindActivity (G.state t) i ≤
      G.data.activity.ν*(1-G.data.activity.g)*H+2*z := by
    linarith [abs_le.mp hn |>.2]
  apply hp.trans
  calc
    _ ≤ 2*(G.data.activity.ν*(1-G.data.activity.g)*H+z) := by linarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) he

/-- D4 with its actual continuous activity input supplies the quiet
comparison plus a nonnegative convolution error. -/
theorem native_trace_error (G : SharpPath N n T Λ) (i : Fin N) (l : Λ)
    {H X : ℝ} (hX : 0 ≤ X) (hl : 0 < G.data.rate l)
    (hx : ∀ s ∈ Icc 0 H, mindActivity (G.state s) i ≤ X)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    mindTrace (G.state t) i l -
      Real.exp (-G.data.rate l*t)*mindTrace (G.state 0) i l ∈ Icc 0 X := by
  have hi : IntervalIntegrable (fun s ↦ mindActivity (G.state s) i) volume 0 t :=
    ((continuous_apply _).comp G.state.continuous).intervalIntegrable _ _
  rw [sharp_trace_expConv G i l ht.1, expConv_eq]
  have hid : G.data.rate l *
      (∫ s in (0:ℝ)..t, Real.exp (-G.data.rate l*(t-s))*mindActivity (G.state s) i) =
      expConv (G.data.rate l) 0 (fun s ↦ mindActivity (G.state s) i) t := by
    rw [expConv_eq]
    simp
  have hh := expConv_bounds hl ht.1 (le_refl (0:ℝ)) hi
    (fun s _ ↦ (G.physical s).1 i)
    (fun s hs ↦ hx s ⟨hs.1, hs.2.trans ht.2⟩)
  rw [max_eq_right hX] at hh
  constructor <;> linarith [hh.1,hh.2]

/-- The entering nonnegative trace F gives rbar<=F and r<=F+X.
The trace perturbation bound is obtained from D4, not supplied as a certificate. -/
theorem native_trace_enclosure (G : SharpPath N n T Λ) (l : Λ)
    {H X F : ℝ} (hX : 0 ≤ X) (hl : 0 < G.data.rate l)
    (hstart : ∀ i, mindTrace (G.state 0) i l ≤ F)
    (hx : ∀ s ∈ Icc 0 H, ∀ i, mindActivity (G.state s) i ≤ X) :
    ∀ t ∈ Icc 0 H, ∀ i,
      let rb := Real.exp (-G.data.rate l*t)*mindTrace (G.state 0) i l
      rb ∈ Icc 0 F ∧ mindTrace (G.state t) i l ∈ Icc 0 (F+X) ∧
      mindTrace (G.state t) i l-rb ∈ Icc 0 X := by
  intro t ht i rb
  have he0 : 0 ≤ Real.exp (-G.data.rate l*t) := (Real.exp_pos _).le
  have he1 : Real.exp (-G.data.rate l*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by simpa only [neg_mul] using (neg_nonpos.mpr (mul_nonneg hl.le ht.1)))
  have hs0 : 0 ≤ mindTrace (G.state 0) i l := (G.physical 0).2 i l
  have hr0 : 0 ≤ rb := mul_nonneg he0 hs0
  have hr1 : rb ≤ F :=
    (mul_le_mul_of_nonneg_right he1 hs0).trans (by simpa using hstart i)
  have hd := native_trace_error G i l hX hl (fun s hs ↦ hx s hs i) ht
  refine ⟨⟨hr0,hr1⟩, ⟨(G.physical t).2 i l, ?_⟩, hd⟩
  dsimp only [rb] at hr1
  linarith [hd.2]

end
end MindFormal.A695LearningValue.Direct

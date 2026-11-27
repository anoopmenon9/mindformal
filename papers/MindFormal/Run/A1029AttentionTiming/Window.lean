/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1029AttentionTiming.Linear
import MindFormal.Run.A1029AttentionTiming.Pool
set_option linter.style.header false

/-! Paper 2, attention timing, (4)–(5) on the actual run from any origin `a ≥ 0`: activity is the
exponential average `F` of its own moving target, plus the innovation's exponential convolution
`Z`, plus the discounted running regulator `e^{−νr} sup_{u≤r} [−e^{νu}(F + Z)(u)]₊`; an innovation
excursion `h` then gives `[F − 2h]₊ ≤ x ≤ F + 4h`. Every writer stays live: `F` reads the run's
actual target, with its links, values, traces, input and native pulse. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The raw innovation of content `i` after the origin `a`. -/
def innov (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a r : ℝ) : ℝ :=
  G.driver (a + r).toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))

/-- The floor push of content `i` after the origin `a`. -/
def pushInc (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a r : ℝ) : ℝ :=
  G.realPush (a + r) i - G.realPush a i

/-- `F`: the exponential average, from `x_i(a)`, of `i`'s actual target after `a`. -/
def targetAvg (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a r : ℝ) : ℝ :=
  expConv G.data.activity.ν (mindActivity (G.state a) i) (fun u ↦ G.target i (a + u)) r

/-- `Z`: the innovation's exponential convolution `∫ e^{−ν(r−u)} dξ(u)`, written by parts. -/
def noiseConv (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a r : ℝ) : ℝ :=
  innov G i a r - G.data.activity.ν *
    ∫ u in (0 : ℝ)..r, Real.exp (-G.data.activity.ν * (r - u)) * innov G i a u

/-- (4)'s running regulator `sup_{0≤u≤r} [−e^{νu}(F + Z)(u)]₊`. -/
def regulator (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a r : ℝ) : ℝ :=
  sSup ((fun u ↦ max (-(Real.exp (G.data.activity.ν * u) *
    (targetAvg G i a u + noiseConv G i a u))) 0) '' Icc 0 r)

/-- The discounted push `e^{νr}V(r)`. -/
def pushWeight (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a r : ℝ) : ℝ :=
  Real.exp (G.data.activity.ν * r) * pushInc G i a r -
    G.data.activity.ν * ∫ u in (0 : ℝ)..r, Real.exp (G.data.activity.ν * u) * pushInc G i a u

theorem innov_continuous (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a : ℝ) :
    Continuous (innov G i a) :=
  ((continuous_apply _).comp (G.driver.continuous.comp
    (continuous_real_toNNReal.comp (continuous_const.add continuous_id)))).sub continuous_const

theorem pushInc_continuous (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a : ℝ) :
    Continuous (pushInc G i a) :=
  ((continuous_apply i).comp (G.realPush.continuous.comp (continuous_const.add continuous_id))).sub
    continuous_const

theorem innov_zero (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a : ℝ) : innov G i a 0 = 0 := by
  simp [innov]

theorem pushInc_zero (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a : ℝ) :
    pushInc G i a 0 = 0 := by
  simp [pushInc]

theorem pushInc_mono (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a p q : ℝ} (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hpq : p ≤ q) : pushInc G i a p ≤ pushInc G i a q := by
  unfold pushInc
  have := (physicalGlobal_reflection_field G i).2.2.1 (mem_Ici.mpr (by linarith))
    (mem_Ici.mpr (by linarith)) (by linarith : a + p ≤ a + q)
  linarith

theorem shifted_target_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) :
    IntervalIntegrable (fun u ↦ G.target i (a + u)) volume 0 r := by
  have h := (G.target_integrable i (by linarith : 0 ≤ a + r)).mono_set
    (show uIcc a (a + r) ⊆ uIcc 0 (a + r) by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc ha le_rfl)
  have := h.comp_add_left a
  simpa using this

/-- I on a window: the shifted increment of the run's activity. -/
theorem window_increment (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) :
    mindActivity (G.state (a + r)) i - mindActivity (G.state a) i =
      (∫ u in (0 : ℝ)..r, G.data.activity.ν *
        (G.target i (a + u) - mindActivity (G.state (a + u)) i)) +
      innov G i a r + pushInc G i a r := by
  have h := G.activity_increment i ha (by linarith : a ≤ a + r)
  rw [intervalIntegral.integral_comp_add_left
    (fun s ↦ G.data.activity.ν * (G.target i s - mindActivity (G.state s) i)) a, add_zero]
  unfold innov pushInc
  linarith

/-- The activity without its innovation and push is the exponential average of the remaining
forcing: `x − ξ − ℓ = expConv(x(a), T − ξ − ℓ)`. -/
theorem window_split (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) :
    mindActivity (G.state (a + r)) i =
      targetAvg G i a r + noiseConv G i a r +
        (pushInc G i a r - G.data.activity.ν *
          ∫ u in (0 : ℝ)..r, Real.exp (-G.data.activity.ν * (r - u)) * pushInc G i a u) := by
  set ν := G.data.activity.ν
  set x : ℝ → ℝ := fun u ↦ mindActivity (G.state (a + u)) i
  have hxc : Continuous x :=
    (continuous_apply _).comp (G.state.continuous.comp (continuous_const.add continuous_id))
  have hT := shifted_target_integrable G i ha hr
  have hξc := innov_continuous G i a
  have hℓc := pushInc_continuous G i a
  let f : ℝ → ℝ := fun u ↦ G.target i (a + u) - innov G i a u - pushInc G i a u
  have hf : IntervalIntegrable f volume 0 r :=
    (hT.sub (hξc.intervalIntegrable _ _)).sub (hℓc.intervalIntegrable _ _)
  obtain ⟨hmac, hmeq⟩ := expConv_integral (ν := ν) (x₀ := x 0) hr hf
  set m := expConv ν (x 0) f
  let R : ℝ → ℝ := fun u ↦ x u - innov G i a u - pushInc G i a u
  have hRc : Continuous R := (hxc.sub hξc).sub hℓc
  have hmc : ContinuousOn m (Icc 0 r) := by
    have := hmac.continuousOn; rwa [uIcc_of_le hr] at this
  have hE := linear_zero (c := -ν) hr (E := fun u ↦ R u - m u) (hRc.continuousOn.sub hmc)
    (fun q hq ↦ by
      have hR : R q - R 0 = ∫ u in (0 : ℝ)..q, ν * (f u - R u) := by
        have hw := window_increment G i ha hq.1
        have hR0 : R 0 = x 0 := by simp [R, innov_zero, pushInc_zero]
        rw [hR0]
        have hfun : (fun u ↦ ν * (f u - R u)) =
            fun u ↦ ν * (G.target i (a + u) - mindActivity (G.state (a + u)) i) := by
          funext u; simp only [f, R, x]; ring
        rw [hfun]
        have hx0 : x 0 = mindActivity (G.state a) i := by simp [x]
        have hRq : R q = mindActivity (G.state (a + q)) i - innov G i a q - pushInc G i a q := rfl
        rw [hRq, hx0]
        linarith
      have hm := hmeq 0 q le_rfl hq.1 hq.2
      have hm0 : m 0 = x 0 := expConv_zero _ _ _
      have hR0 : R 0 = x 0 := by simp [R, innov_zero, pushInc_zero]
      have hsub : uIcc 0 q ⊆ uIcc 0 r := by
        rw [uIcc_of_le hq.1, uIcc_of_le hr]; exact Icc_subset_Icc le_rfl hq.2
      have hfR : IntervalIntegrable (fun u ↦ ν * (f u - R u)) volume 0 q :=
        ((hf.mono_set hsub).sub (hRc.intervalIntegrable _ _)).const_mul ν
      have hfm : IntervalIntegrable (fun u ↦ ν * (f u - m u)) volume 0 q :=
        ((hf.mono_set hsub).sub
          ((hmc.mono (Icc_subset_Icc le_rfl hq.2)).intervalIntegrable_of_Icc hq.1)).const_mul ν
      have hint : (∫ u in (0 : ℝ)..q, ν * (f u - R u)) - ∫ u in (0 : ℝ)..q, ν * (f u - m u) =
          -ν * ∫ u in (0 : ℝ)..q, (R u - m u) := by
        rw [← intervalIntegral.integral_sub hfR hfm, ← intervalIntegral.integral_const_mul]
        congr 1; funext u; ring
      change R q - m q = -ν * ∫ u in (0 : ℝ)..q, (R u - m u)
      linarith)
  have hRm : R r = m r := by linarith [hE r ⟨hr, le_rfl⟩]
  have hsplit : m r = targetAvg G i a r - expConv ν 0 (innov G i a) r -
      expConv ν 0 (pushInc G i a) r := by
    change expConv ν (x 0) (fun u ↦ (G.target i (a + u) - innov G i a u) - pushInc G i a u) r = _
    rw [expConv_sub_forcing (hT.sub (hξc.intervalIntegrable _ _)) (hℓc.intervalIntegrable _ _),
      expConv_sub_forcing hT (hξc.intervalIntegrable _ _)]
    simp only [x, add_zero]
    rfl
  rw [expConv_eq, expConv_eq] at hsplit
  simp only [mul_zero, zero_add] at hsplit
  simp only [R, x] at hRm
  unfold noiseConv
  linarith

theorem pushWeight_eq (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a r : ℝ) :
    Real.exp (G.data.activity.ν * r) * (pushInc G i a r - G.data.activity.ν *
      ∫ u in (0 : ℝ)..r, Real.exp (-G.data.activity.ν * (r - u)) * pushInc G i a u) =
      pushWeight G i a r := by
  unfold pushWeight
  rw [mul_sub, ← mul_assoc, mul_comm (Real.exp _) G.data.activity.ν, mul_assoc,
    ← intervalIntegral.integral_const_mul]
  congr 2
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-- The discounted push never decreases. -/
theorem pushWeight_mono (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a p q : ℝ} (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hpq : p ≤ q) : pushWeight G i a p ≤ pushWeight G i a q := by
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  set P := pushInc G i a
  have hPc := pushInc_continuous G i a
  have hint : (∫ u in (0 : ℝ)..q, Real.exp (ν * u) * P u) =
      (∫ u in (0 : ℝ)..p, Real.exp (ν * u) * P u) + ∫ u in p..q, Real.exp (ν * u) * P u :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun u ↦ Real.exp (ν * u)).mul hPc |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u ↦ Real.exp (ν * u)).mul hPc |>.intervalIntegrable _ _)).symm
  have hbound : (∫ u in p..q, Real.exp (ν * u) * P u) ≤
      ∫ u in p..q, Real.exp (ν * u) * P q := by
    apply intervalIntegral.integral_mono_on hpq
    · exact ((by fun_prop : Continuous fun u ↦ Real.exp (ν * u)).mul hPc).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun u ↦ Real.exp (ν * u) * P q).intervalIntegrable _ _
    · intro u hu
      exact mul_le_mul_of_nonneg_left (pushInc_mono G i ha (hp.trans hu.1) hu.2)
        (Real.exp_pos _).le
  have hexp : ν * ∫ u in p..q, Real.exp (ν * u) * P q =
      P q * (Real.exp (ν * q) - Real.exp (ν * p)) := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ u ∈ uIcc p q, HasDerivAt (fun u ↦ Real.exp (ν * u) / ν) (Real.exp (ν * u)) u := by
      intro u _
      have := ((hasDerivAt_id u).const_mul ν).exp.div_const ν
      simp only [id, mul_one] at this
      rwa [mul_div_assoc, div_self hν.ne', mul_one] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u ↦ Real.exp (ν * u)).intervalIntegrable _ _)]
    field_simp
    try ring
  have hPm := pushInc_mono G i ha hp hpq
  have hPp : 0 ≤ P p := by
    have := pushInc_mono G i ha le_rfl hp; rwa [pushInc_zero] at this
  have he : Real.exp (ν * p) ≤ Real.exp (ν * q) := Real.exp_le_exp.mpr (by nlinarith)
  unfold pushWeight
  rw [hint, mul_add]
  have := mul_le_mul_of_nonneg_left hbound hν.le
  nlinarith [Real.exp_pos (ν * p)]

/-- The discounted push is flat where the push is. -/
theorem pushWeight_flat (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a p q : ℝ}
    (hpq : p ≤ q) (hflat : ∀ u ∈ Icc p q, pushInc G i a u = pushInc G i a q) :
    pushWeight G i a p = pushWeight G i a q := by
  unfold pushWeight
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  set P := pushInc G i a
  have hPc := pushInc_continuous G i a
  have hint : (∫ u in (0 : ℝ)..q, Real.exp (ν * u) * P u) =
      (∫ u in (0 : ℝ)..p, Real.exp (ν * u) * P u) + ∫ u in p..q, Real.exp (ν * u) * P u :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun u ↦ Real.exp (ν * u)).mul hPc |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u ↦ Real.exp (ν * u)).mul hPc |>.intervalIntegrable _ _)).symm
  have hconst : (∫ u in p..q, Real.exp (ν * u) * P u) = ∫ u in p..q, Real.exp (ν * u) * P q := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hpq] at hu
    simp only [hflat u hu]
  have hexp : ν * ∫ u in p..q, Real.exp (ν * u) * P q =
      P q * (Real.exp (ν * q) - Real.exp (ν * p)) := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ u ∈ uIcc p q, HasDerivAt (fun u ↦ Real.exp (ν * u) / ν) (Real.exp (ν * u)) u := by
      intro u _
      have := ((hasDerivAt_id u).const_mul ν).exp.div_const ν
      simp only [id, mul_one] at this
      rwa [mul_div_assoc, div_self hν.ne', mul_one] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u ↦ Real.exp (ν * u)).intervalIntegrable _ _)]
    field_simp
    try ring
  have hPp : P p = P q := hflat p ⟨le_rfl, hpq⟩
  rw [hint, hconst, mul_add, hexp, hPp]
  ring

end
end MindFormal.A1029AttentionTiming

/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.Window
set_option linter.style.header false

/-! Paper 2, attention timing, (4) and (5) on the actual run: the discounted floor push is the
running regulator of the reflected path (Skorokhod's identity), which gives the exact
representation (4); an innovation excursion `h` then gives the envelope (5). -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem pushWeight_zero (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a : ℝ) :
    pushWeight G i a 0 = 0 := by
  simp [pushWeight, pushInc_zero]

theorem pushWeight_continuous (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a : ℝ) :
    Continuous (pushWeight G i a) := by
  unfold pushWeight
  have hP := pushInc_continuous G i a
  exact ((by fun_prop : Continuous fun r ↦ Real.exp (G.data.activity.ν * r)).mul hP).sub
    (continuous_const.mul (intervalIntegral.continuous_primitive
      (fun _ _ ↦ ((by fun_prop : Continuous fun u ↦ Real.exp (G.data.activity.ν * u)).mul
        hP).intervalIntegrable _ _) 0))

/-- `e^{νr} x_i(a + r) = e^{νr}(F + Z)(r) + K(r)`, with `K` the discounted push. -/
theorem weighted_activity (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) :
    Real.exp (G.data.activity.ν * r) * mindActivity (G.state (a + r)) i =
      Real.exp (G.data.activity.ν * r) * (targetAvg G i a r + noiseConv G i a r) +
        pushWeight G i a r := by
  rw [window_split G i ha hr, ← pushWeight_eq]
  ring

/-- **Skorokhod's identity on the run.** The discounted push equals the running regulator
`sup_{0≤u≤r} [−e^{νu}(F + Z)(u)]₊`. -/
theorem pushWeight_eq_regulator (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) : pushWeight G i a r = regulator G i a r := by
  set ν := G.data.activity.ν
  set x : ℝ → ℝ := fun u ↦ mindActivity (G.state (a + u)) i
  have hxc : Continuous x :=
    (continuous_apply _).comp (G.state.continuous.comp (continuous_const.add continuous_id))
  have hxnn (u : ℝ) : 0 ≤ x u := (G.realPath (a + u)).property.1 i
  set K := pushWeight G i a
  have hKc : Continuous K := pushWeight_continuous G i a
  let y : ℝ → ℝ := fun u ↦ Real.exp (ν * u) * x u - K u
  have hyc : Continuous y := ((by fun_prop : Continuous fun u ↦ Real.exp (ν * u)).mul hxc).sub hKc
  have hy (u : ℝ) (hu : 0 ≤ u) :
      Real.exp (ν * u) * (targetAvg G i a u + noiseConv G i a u) = y u := by
    have := weighted_activity G i ha hu
    simp only [y, x]
    linarith
  let g : ℝ → ℝ := fun u ↦ max (-(y u)) 0
  have hgc : Continuous g := (hyc.neg).max continuous_const
  have himg : ((fun u ↦ max (-(Real.exp (ν * u) *
      (targetAvg G i a u + noiseConv G i a u))) 0) '' Icc 0 r) = g '' Icc 0 r := by
    apply Set.image_congr
    intro u hu
    simp only [g, hy u hu.1]
  have hbdd : BddAbove (g '' Icc 0 r) := isCompact_Icc.bddAbove_image hgc.continuousOn
  have hne : (g '' Icc 0 r).Nonempty := ⟨g 0, 0, ⟨le_rfl, hr⟩, rfl⟩
  have hK0 : K 0 = 0 := pushWeight_zero G i a
  have hKmono : ∀ p q, 0 ≤ p → p ≤ q → K p ≤ K q := fun p q hp hpq ↦ pushWeight_mono G i ha hp hpq
  have hKnn : 0 ≤ K r := hK0 ▸ hKmono 0 r le_rfl hr
  have hxy (u : ℝ) : Real.exp (ν * u) * x u = y u + K u := by simp only [y]; ring
  unfold regulator
  rw [himg]
  apply le_antisymm
  · -- K r is attained: at the last zero of the activity, or K r = 0
    by_cases hz : ∃ u ∈ Icc 0 r, x u = 0
    · set Z0 := {u | u ∈ Icc 0 r ∧ x u = 0}
      have hZc : IsClosed Z0 := isClosed_Icc.inter (isClosed_eq hxc continuous_const)
      have hZne : Z0.Nonempty := hz
      have hZb : BddAbove Z0 := ⟨r, fun u hu ↦ hu.1.2⟩
      set τ := sSup Z0
      have hτ : τ ∈ Z0 := hZc.csSup_mem hZne hZb
      have hpos : ∀ s ∈ Ioc (a + τ) (a + r), 0 < mindActivity (G.state s) i := by
        intro s hs
        have hsu : s - a ∈ Icc 0 r := ⟨by linarith [hs.1, hτ.1.1], by linarith [hs.2]⟩
        have hnz : x (s - a) ≠ 0 := by
          intro h0
          have := le_csSup hZb ⟨hsu, h0⟩
          linarith [hs.1]
        have : x (s - a) = mindActivity (G.state s) i := by simp [x]
        rw [← this]
        exact lt_of_le_of_ne (hxnn _) (Ne.symm hnz)
      have hflat := push_flat G i (by linarith [hτ.1.1]) (by linarith [hτ.1.2]) hpos
      have hPflat : ∀ u ∈ Icc τ r, pushInc G i a u = pushInc G i a r := by
        intro u hu
        have h1 := pushInc_mono G i ha (hτ.1.1.trans hu.1) hu.2
        have h2 := pushInc_mono G i ha hτ.1.1 hu.1
        have h3 : pushInc G i a τ = pushInc G i a r := by unfold pushInc; rw [hflat]
        linarith
      have hKτ : K τ = K r := pushWeight_flat G i hτ.1.2 hPflat
      have hgτ : K τ ≤ g τ := by
        have := hxy τ
        rw [hτ.2, mul_zero] at this
        exact le_max_of_le_left (by linarith)
      rw [← hKτ]
      exact hgτ.trans (le_csSup hbdd ⟨τ, hτ.1, rfl⟩)
    · push Not at hz
      have hpos : ∀ s ∈ Ioc a (a + r), 0 < mindActivity (G.state s) i := by
        intro s hs
        have hsu : s - a ∈ Icc 0 r := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have : x (s - a) = mindActivity (G.state s) i := by simp [x]
        rw [← this]
        exact lt_of_le_of_ne (hxnn _) (Ne.symm (hz _ hsu))
      have hflat := push_flat G i ha (by linarith) hpos
      have hPflat : ∀ u ∈ Icc 0 r, pushInc G i a u = pushInc G i a r := by
        intro u hu
        have h1 := pushInc_mono G i ha hu.1 hu.2
        have h2 := pushInc_mono G i ha le_rfl hu.1
        have h3 : pushInc G i a r = 0 := by unfold pushInc; rw [← hflat]; ring
        rw [pushInc_zero] at h2
        linarith
      have hKr : K r = 0 := (pushWeight_flat G i hr hPflat).symm.trans hK0
      rw [hKr]
      exact (le_max_right _ _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hr⟩, rfl⟩)
  · apply csSup_le hne
    rintro _ ⟨u, hu, rfl⟩
    refine max_le ?_ hKnn
    have := hxy u
    have := mul_nonneg (Real.exp_pos (ν * u)).le (hxnn u)
    have := hKmono u r hu.1 hu.2
    linarith

/-- **(4).** On every complete run, from every origin `a ≥ 0`:
`x_i(a + r) = F(r) + Z(r) + e^{−νr} sup_{0≤u≤r} [−e^{νu}(F + Z)(u)]₊`, with `F` the exponential
average of `i`'s actual target from `x_i(a)` and `Z` the innovation's exponential convolution. -/
theorem window_rep (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) :
    mindActivity (G.state (a + r)) i =
      targetAvg G i a r + noiseConv G i a r +
        Real.exp (-G.data.activity.ν * r) * regulator G i a r := by
  have h := weighted_activity G i ha hr
  rw [pushWeight_eq_regulator G i ha hr] at h
  have he : Real.exp (-G.data.activity.ν * r) * Real.exp (G.data.activity.ν * r) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc mindActivity (G.state (a + r)) i
      = Real.exp (-G.data.activity.ν * r) *
          (Real.exp (G.data.activity.ν * r) * mindActivity (G.state (a + r)) i) := by
        rw [← mul_assoc, he, one_mul]
    _ = _ := by rw [h, mul_add, ← mul_assoc, he, one_mul]

theorem targetAvg_nonneg (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) : 0 ≤ targetAvg G i a r :=
  (expConv_bounds G.data.activity.ν_pos hr ((G.realPath a).property.1 i)
    (shifted_target_integrable G i ha hr) (fun w _ ↦ (G.target_bounds i (a + w)).1)
    (fun w _ ↦ (G.target_bounds i (a + w)).2.le)).1

/-- An innovation excursion `h` gives `|Z| ≤ 2h`. -/
theorem noiseConv_bound (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r h : ℝ} (hr : 0 ≤ r)
    (hh : ∀ u ∈ Icc 0 r, |innov G i a u| ≤ h) : |noiseConv G i a r| ≤ 2 * h := by
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  have h0 : 0 ≤ h := (abs_nonneg _).trans (hh 0 ⟨le_rfl, hr⟩)
  have hc := innov_continuous G i a
  have hint : |∫ u in (0 : ℝ)..r, Real.exp (-ν * (r - u)) * innov G i a u| ≤
      ∫ u in (0 : ℝ)..r, Real.exp (-ν * (r - u)) * h := by
    refine (intervalIntegral.abs_integral_le_integral_abs hr).trans ?_
    apply intervalIntegral.integral_mono_on hr
    · exact ((by fun_prop : Continuous fun u ↦ Real.exp (-ν * (r - u))).mul hc).abs
        |>.intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun u ↦ Real.exp (-ν * (r - u)) * h).intervalIntegrable _ _
    · intro u hu
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hh u hu) (Real.exp_pos _).le
  have hexp : ν * ∫ u in (0 : ℝ)..r, Real.exp (-ν * (r - u)) * h = h * (1 - Real.exp (-ν * r)) := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ u ∈ uIcc 0 r, HasDerivAt (fun u ↦ Real.exp (-ν * (r - u)) / ν)
        (Real.exp (-ν * (r - u))) u := by
      intro u _
      have h1 : HasDerivAt (fun u ↦ -ν * (r - u)) ν u := by
        simpa using ((hasDerivAt_id u).const_sub r).const_mul (-ν)
      have := h1.exp.div_const ν
      rwa [mul_div_assoc, div_self hν.ne', mul_one] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u ↦ Real.exp (-ν * (r - u))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    field_simp
    try ring
  have he : 0 < Real.exp (-ν * r) := Real.exp_pos _
  unfold noiseConv
  rw [abs_le]
  have hξr := abs_le.mp (hh r ⟨hr, le_rfl⟩)
  have hI := abs_le.mp hint
  have h1 := mul_le_mul_of_nonneg_left hI.2 hν.le
  have h2 := mul_le_mul_of_nonneg_left hI.1 hν.le
  rw [hexp] at h1
  rw [mul_neg, hexp] at h2
  constructor <;> nlinarith

/-- **(5).** An innovation excursion `h` on `[0, r]` from origin `a` gives
`[F − 2h]₊ ≤ x_i(a + r) ≤ F + 4h`. -/
theorem window_envelope (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r h : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hh : ∀ u ∈ Icc 0 r, |innov G i a u| ≤ h) :
    max (targetAvg G i a r - 2 * h) 0 ≤ mindActivity (G.state (a + r)) i ∧
      mindActivity (G.state (a + r)) i ≤ targetAvg G i a r + 4 * h := by
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  have h0 : 0 ≤ h := (abs_nonneg _).trans (hh 0 ⟨le_rfl, hr⟩)
  have hrep := window_rep G i ha hr
  have hZ := abs_le.mp (noiseConv_bound G i hr hh)
  have hreg : regulator G i a r ≤ Real.exp (ν * r) * (2 * h) := by
    unfold regulator
    apply csSup_le ((nonempty_Icc.mpr hr).image _)
    rintro _ ⟨u, hu, rfl⟩
    refine max_le ?_ (by positivity)
    have hZu := abs_le.mp (noiseConv_bound G i hu.1 fun w hw ↦ hh w ⟨hw.1, hw.2.trans hu.2⟩)
    have hF := targetAvg_nonneg G i ha hu.1
    have heu : Real.exp (ν * u) ≤ Real.exp (ν * r) := Real.exp_le_exp.mpr (by nlinarith [hu.2])
    nlinarith [Real.exp_pos (ν * u)]
  have hreg0 : 0 ≤ regulator G i a r := by
    unfold regulator
    have hb : BddAbove ((fun u ↦ max (-(Real.exp (ν * u) *
        (targetAvg G i a u + noiseConv G i a u))) 0) '' Icc 0 r) :=
      ⟨Real.exp (ν * r) * (2 * h), by
        rintro _ ⟨u, hu, rfl⟩
        refine max_le ?_ (by positivity)
        have hZu := abs_le.mp (noiseConv_bound G i hu.1 fun w hw ↦ hh w ⟨hw.1, hw.2.trans hu.2⟩)
        have hF := targetAvg_nonneg G i ha hu.1
        have heu : Real.exp (ν * u) ≤ Real.exp (ν * r) :=
          Real.exp_le_exp.mpr (by nlinarith [hu.2])
        nlinarith [Real.exp_pos (ν * u)]⟩
    exact (le_max_right _ _).trans (le_csSup hb ⟨0, ⟨le_rfl, hr⟩, rfl⟩)
  have he : Real.exp (-ν * r) * Real.exp (ν * r) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hdisc : Real.exp (-ν * r) * regulator G i a r ≤ 2 * h := by
    calc Real.exp (-ν * r) * regulator G i a r ≤ Real.exp (-ν * r) * (Real.exp (ν * r) * (2 * h)) :=
          mul_le_mul_of_nonneg_left hreg (Real.exp_pos _).le
      _ = 2 * h := by rw [← mul_assoc, he, one_mul]
  have hdisc0 : 0 ≤ Real.exp (-ν * r) * regulator G i a r := mul_nonneg (Real.exp_pos _).le hreg0
  have hx0 : 0 ≤ mindActivity (G.state (a + r)) i := (G.realPath (a + r)).property.1 i
  refine ⟨max_le (by linarith) hx0, by linarith⟩

end
end MindFormal.A1029AttentionTiming

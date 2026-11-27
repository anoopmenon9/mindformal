import MindFormal.Run.A876HistoryRepair.ClockValues

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

def clockEarly (b : Bool) (t : ℝ) : ℝ := if b then 4*t-t^2 else 3*t
def clockEarlySlope (b : Bool) (t : ℝ) : ℝ := if b then 4-2*t else 3

theorem clockEarly_continuous (b : Bool) : Continuous (clockEarly b) := by
  cases b <;> unfold clockEarly <;> dsimp <;> fun_prop

theorem clockEarlySlope_continuous (b : Bool) : Continuous (clockEarlySlope b) := by
  cases b <;> unfold clockEarlySlope <;> dsimp <;> fun_prop

theorem clockEarly_deriv (b : Bool) (t : ℝ) :
    HasDerivAt (clockEarly b) (clockEarlySlope b t) t := by
  cases b
  · change HasDerivAt (fun y : ℝ ↦ 3*y) 3 t
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (3:ℝ)
  · change HasDerivAt (fun y : ℝ ↦ 4*y-y^2) (4-2*t) t
    have h1 : HasDerivAt (fun y : ℝ ↦ 4*y) 4 t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (4:ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ y^2) (2*t) t := by
      convert hasDerivAt_pow 2 t using 1
      norm_num
    exact h1.sub h2

theorem clockDose_early (b : Bool) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    clockDose b t = clockEarlySlope b t + 2*clockEarly b t - 2 := by
  have ht5 : t ≤ 5 := ht.2.trans (by norm_num)
  cases b <;> simp [clockDose,clockEarly,clockEarlySlope,
    min_eq_right ht5,max_eq_right ht.1,ht.2] <;> ring

/-- The polynomial read is forced by III and the primitive input on the
first window. Neither event times nor selected paths enter this uniqueness
argument. -/
theorem clock_read_early_unique (w : ℝ → ℝ) (hc : Continuous w) (b : Bool)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, w t =
      ∫ s in (0:ℝ)..t, clockDose b s - 2*w s + 2)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w t = clockEarly b t := by
  let e := fun s ↦ w s - clockEarly b s
  have hec : Continuous e := hc.sub (clockEarly_continuous b)
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      e s = 0 + (∫ u in (0:ℝ)..s, (0 - 2 * e u)) + 0 := by
    have hs1 : s ≤ 1 := hs.2.trans ht.2
    have hpoly : w s = ∫ u in (0:ℝ)..s,
        clockEarlySlope b u + 2*clockEarly b u - 2*w u := by
      rw [hw s ⟨hs.1,hs1⟩]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hs.1] at hu
      dsimp only
      rw [clockDose_early b u ⟨hu.1,hu.2.trans hs1⟩]
      ring
    have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u (_ : u ∈ uIcc (0:ℝ) s) ↦ clockEarly_deriv b u)
      ((clockEarlySlope_continuous b).intervalIntegrable 0 s)
    have hz : clockEarly b 0 = 0 := by cases b <;> norm_num [clockEarly]
    rw [hz,sub_zero] at ha
    have hfi : IntervalIntegrable (fun u : ℝ ↦
        clockEarlySlope b u + 2*clockEarly b u - 2*w u) volume 0 s := by
      apply Continuous.intervalIntegrable
      exact ((clockEarlySlope_continuous b).add
        (continuous_const.mul (clockEarly_continuous b))).sub (continuous_const.mul hc)
    dsimp only [e]
    rw [hpoly,← ha,zero_add,add_zero,← intervalIntegral.integral_sub
      hfi
      ((clockEarlySlope_continuous b).intervalIntegrable 0 s)]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [e]
    ring
  have hz := linear_variation (W0 := 0) ht.1 e (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ 0) (intervalIntegrable_const) (intervalIntegrable_const)
    hec continuous_const he
  simp only [mul_zero,intervalIntegral.integral_zero,zero_add,sub_zero] at hz
  dsimp only [e] at hz
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem clock_native_early (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0:ℝ) 1,
      clockRead ((clockRun G hG bit hm ω).state t) 0 = clockEarly (bit ω) t := by
  filter_upwards [clock_native_read_integral G hG bit hm] with ω hω t ht
  apply clock_read_early_unique _ (by unfold clockRead mindValue; fun_prop) (bit ω) _ t ht
  intro s hs
  exact hω s ⟨hs.1,hs.2.trans (by norm_num)⟩

end
end MindFormal.A876HistoryRepair

import MindFormal.Run.A876HistoryRepair.ClockMatch

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

theorem clockDose_late (b : Bool) (t : ℝ) (ht : t ∈ Ioc (1:ℝ) 5) :
    clockDose b t = 4 := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  simp [clockDose,min_eq_right ht.2,max_eq_right ht0,not_le.mpr ht.1]

theorem clockDose_integrable (b : Bool) (a t : ℝ) :
    IntervalIntegrable (clockDose b) volume a t := by
  have hm : Measurable (clockDose b) :=
    clockDose_measurable.comp (measurable_const.prodMk measurable_id)
  apply (intervalIntegrable_const (c := (31:ℝ))).mono_fun' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s ↦ by
    change ‖clockDose b s‖ ≤ 31
    rw [Real.norm_eq_abs,abs_of_nonneg (clockDose_bounds b s).1]
    exact (clockDose_bounds b s).2

/-- The post-cut read remains above threshold by III. Its constant value
is derived from the realized integral equation, not imposed on a path. -/
theorem clock_read_late_unique (w : ℝ → ℝ) (hc : Continuous w) (b : Bool)
    (hw : ∀ t ∈ Icc (0:ℝ) 5, w t =
      ∫ s in (0:ℝ)..t, clockDose b s - 2*w s + 2)
    (h1 : w 1 = 3) (t : ℝ) (ht : t ∈ Icc (1:ℝ) 5) : w t = 3 := by
  let f := fun s ↦ clockDose b s - 2*w s + 2
  have hf a c : IntervalIntegrable f volume a c :=
    ((clockDose_integrable b a c).sub
      ((continuous_const.mul hc).intervalIntegrable a c)).add intervalIntegrable_const
  let e := fun s ↦ w (1+s) - 3
  have hec : Continuous e := by dsimp [e]; fun_prop
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) (t-1)) :
      e s = 0 + (∫ u in (0:ℝ)..s, (0 - 2*e u)) + 0 := by
    have hs5 : 1+s ≤ 5 := by linarith [ht.2,hs.2]
    have hws := hw (1+s) ⟨by linarith [hs.1],hs5⟩
    have hw1 := hw 1 ⟨by norm_num,by norm_num⟩
    rw [h1] at hw1
    have ha := intervalIntegral.integral_add_adjacent_intervals (hf 0 1) (hf 1 (1+s))
    have hi : (∫ u in (1:ℝ)..(1+s), f u) =
        ∫ u in (1:ℝ)..(1+s), -2*(w u-3) := by
      apply intervalIntegral.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u hu
      rw [uIoc_of_le (by linarith [hs.1])] at hu
      dsimp only [f]
      rw [clockDose_late b u ⟨hu.1,hu.2.trans hs5⟩]
      ring
    have hshift := intervalIntegral.integral_comp_add_left
      (fun u ↦ -2*(w u-3)) (a := (0:ℝ)) (b := s) 1
    simp only [add_zero] at hshift
    have hi' : (∫ u in (0:ℝ)..s, (0-2*e u)) =
        ∫ u in (1:ℝ)..(1+s), -2*(w u-3) := by
      convert hshift using 1
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only [e]
      ring
    dsimp only [e]
    rw [zero_add,add_zero,hi']
    change w (1+s) - 3 = _
    change w (1+s) = ∫ u in (0:ℝ)..(1+s), f u at hws
    change 3 = ∫ u in (0:ℝ)..1, f u at hw1
    linarith
  have hz := linear_variation (W0 := 0) (show 0 ≤ t-1 by linarith [ht.1])
    e (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0)
    intervalIntegrable_const intervalIntegrable_const hec continuous_const he
  simp only [mul_zero,intervalIntegral.integral_zero,zero_add,sub_zero] at hz
  dsimp only [e] at hz
  have hadd : 1+(t-1) = t := by ring
  rw [hadd] at hz
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem clock_native_late (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (1:ℝ) 5,
      clockRead ((clockRun G hG bit hm ω).state t) 0 = 3 ∧
      clockRead ((clockRun G hG bit hm ω).state t) 1 = 1 := by
  filter_upwards [clock_native_read_integral G hG bit hm,
    clock_native_read_at_one G hG bit hm,clock_run_fields G hG bit hm]
    with ω hv h1 hω t ht
  let R := clockRun G hG bit hm ω
  have h0 := clock_read_late_unique (fun s ↦ clockRead (R.state s) 0)
    (by unfold clockRead mindValue; fun_prop) (bit ω) hv (by simpa using h1 0) t ht
  have hn : ∀ s i, R.driver s (.inr (.inr (.inl (i,0,())))) =
      R.driver s (.inr (.inr (.inl (i,1,())))) := by
    intro s i
    rw [hω.1,clock_driver_coordinates,clock_driver_coordinates]
  refine ⟨h0,?_⟩
  have hh := clock_read_offset R rfl rfl hn t ⟨by linarith [ht.1],ht.2⟩
  linarith

/-- The next event is at the actual release of the previous event.
Both clocks have their own pause and their own earlier native event. -/
theorem clock_native_second_events (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ c,
      (((clockRun G hG bit hm ω).native 5 c).search 1).event =
        some (clockFirst (bit ω)+4,0) ∧
      ((clockRun G hG bit hm ω).native 5 c).release 2 = clockFirst (bit ω)+8 := by
  filter_upwards [clock_native_first_events G hG bit hm,clock_native_late G hG bit hm]
    with ω hf hl c
  let R := clockRun G hG bit hm ω
  have hc := native_schedule_horizon_compatible (show (1:ℝ) ≤ 5 by norm_num)
    (R.native 1 c) (R.native 5 c) 0
  have hfirst := ((censorNativeEvent_some 1 _ (clockFirst (bit ω),0)).mp
    (hc.symm.trans (hf c).1)).1
  have hr := (R.native 5 c).next_release 0 _ _ hfirst
  have ht : clockFirst (bit ω)+4 ∈ Icc (1:ℝ) 5 := by
    have hb := clockFirst_bounds (bit ω)
    constructor <;> linarith [hb.1,hb.2]
  have hv := hl _ ht
  have he : ((R.native 5 c).search 1).event = some (clockFirst (bit ω)+4,0) := by
    apply (native_event_iff _ 0).mpr
    refine ⟨le_of_eq hr,ht.2,?_,?_,?_,?_⟩
    · exact (clock_guard_iff R rfl c _ _).mpr (by linarith [hv.1])
    · intro s hs hlt
      rw [hr] at hs
      exact False.elim (not_lt_of_ge hs hlt)
    · intro j _
      rw [clock_score R rfl,clock_score R rfl]
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · exact le_rfl
      · linarith [hv.1,hv.2]
    · intro j _ _
      exact Fin.zero_le j
  refine ⟨he,?_⟩
  have hn := (R.native 5 c).next_release 1 _ _ he
  have h4 : R.pause c = 4 := by cases c <;> rfl
  exact hn.trans (by rw [h4]; ring)

end
end MindFormal.A876HistoryRepair

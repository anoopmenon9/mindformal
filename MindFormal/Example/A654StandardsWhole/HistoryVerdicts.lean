import MindFormal.Example.A654StandardsWhole.HistoryCases

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole.History
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

abbrev history (j : Fin 5) (ω : Ω) := (trial G hG j).supportHistory ω
def read (j : Fin 5) (ω : Ω) (t : ℝ) : ℝ := mindActivity ((history G hG j ω).state t) 0
def trace (j : Fin 5) (ω : Ω) (t : ℝ) : ℝ := mindTrace ((history G hG j ω).state t) 0 ()

set_option maxHeartbeats 2000000 in
-- Reducing the dependent native construction requires extra elaboration heartbeats.
theorem slow_trace {j : Fin 5} {ω : Ω} (hω : TrialEnclosed G hG j ω)
    (hr : rateChoice j = 1 / 1000) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    997 / 100 ≤ trace G hG j ω t := by
  have hb := (trace_enclosure (rate_positive j) (residueChoice j) (startChoice j)
    G hG (inputChoice j) (start_nonnegative j) (input_nonnegative j) hω ht).1
  have he := Real.add_one_le_exp (-(rateChoice j : ℝ) * t)
  rw [hr] at he
  conv at hb => lhs; rw [hr]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at he hb
  change _ ≤ trace G hG j ω t at hb
  nlinarith [ht.2]

theorem fast_trace {j : Fin 5} {ω : Ω} (hω : TrialEnclosed G hG j ω)
    (hr : rateChoice j = 10000) {t : ℝ} (ht : t ∈ Icc (1 / 10 : ℝ) 3) :
    trace G hG j ω t ≤ 101 / 100 := by
  have hb := (trace_enclosure (rate_positive j) (residueChoice j) (startChoice j)
    G hG (inputChoice j) (start_nonnegative j) (input_nonnegative j) hω
      ⟨by linarith [ht.1],ht.2⟩).2
  have he : Real.exp (-(rateChoice j : ℝ) * t) ≤ 1 / 1001 := by
    calc
      _ ≤ Real.exp (-(1000 : ℝ)) := Real.exp_le_exp.mpr (by norm_num [hr]; linarith [ht.1])
      _ ≤ _ := by
        simpa only [show (1 : ℝ) + 1000 = 1001 by norm_num] using
          exp_negative_bound (by norm_num : (0 : ℝ) ≤ 1000)
  change trace G hG j ω t ≤ _ at hb
  linarith

theorem raw_error {j : Fin 5} {ω : Ω} (hω : TrialEnclosed G hG j ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    let R := history G hG j ω
    |raw (residueChoice j) (R.state t) (R.input t) (R.pulse t) -
      ((inputChoice j : ℝ) + (residueChoice j : ℝ) * trace G hG j ω t)| ≤ 1 / 500000 :=
  native_raw_enclosure (rate_positive j) (residueChoice j) (startChoice j)
    G hG (inputChoice j) (start_nonnegative j) (input_nonnegative j) hω
      (writers_checked j) (start_upper j) ht

theorem targets {ω : Ω} (hω : ∀ j, TrialEnclosed G hG j ω) :
    (∀ t ∈ Icc (0 : ℝ) 3, 4 / 5 ≤ (history G hG 0 ω).target 0 t) ∧
    (∀ t ∈ Icc (1 / 10 : ℝ) 3, (history G hG 1 ω).target 0 t ≤ 81 / 200) ∧
    (∀ t ∈ Icc (0 : ℝ) 3, (history G hG 2 ω).target 0 t ≤ 0) ∧
    (∀ t ∈ Icc (1 / 10 : ℝ) 3, 3 / 4 ≤ (history G hG 3 ω).target 0 t) ∧
    (∀ t ∈ Icc (0 : ℝ) 3, (history G hG 4 ω).target 0 t ≤ 0) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    have htr := slow_trace G hG (hω 0) rfl ht
    have he := raw_error G hG (hω 0) ht
    norm_num [inputChoice,residueChoice] at he
    let z := raw 1 ((history G hG 0 ω).state t)
      ((history G hG 0 ω).input t) ((history G hG 0 ω).pulse t)
    rw [target_formula]
    change 4 / 5 ≤ max (max z 0 / (1 + max z 0) - 1 / 10) 0
    apply target_lower (le_max_right _ _)
    have hm : z ≤ max z 0 := le_max_left _ _
    change |z - _| ≤ _ at he
    nlinarith [(abs_le.mp he).1]
  · intro t ht
    have htr := fast_trace G hG (hω 1) rfl ht
    have he := raw_error G hG (hω 1) ⟨by linarith [ht.1],ht.2⟩
    norm_num [inputChoice,residueChoice] at he
    let z := raw 1 ((history G hG 1 ω).state t)
      ((history G hG 1 ω).input t) ((history G hG 1 ω).pulse t)
    rw [target_formula]
    change max (max z 0 / (1 + max z 0) - 1 / 10) 0 ≤ 81 / 200
    apply target_upper (le_max_right _ _) (by norm_num)
    change |z - _| ≤ _ at he
    have hm : max z 0 ≤ 101 / 100 + 1 / 500000 :=
      max_le (by linarith [(abs_le.mp he).2]) (by norm_num)
    nlinarith
  · intro t ht
    have htr := slow_trace G hG (hω 2) rfl ht
    have he := raw_error G hG (hω 2) ht
    norm_num [inputChoice,residueChoice] at he
    let z := raw (-1) ((history G hG 2 ω).state t)
      ((history G hG 2 ω).input t) ((history G hG 2 ω).pulse t)
    rw [target_formula]
    change max (max z 0 / (1 + max z 0) - 1 / 10) 0 ≤ 0
    apply target_upper (le_max_right _ _) (by norm_num)
    change |z - _| ≤ _ at he
    have hm : max z 0 ≤ 1 / 10 :=
      max_le (by linarith [(abs_le.mp he).2]) (by norm_num)
    nlinarith
  · intro t ht
    have htr := fast_trace G hG (hω 3) rfl ht
    have he := raw_error G hG (hω 3) ⟨by linarith [ht.1],ht.2⟩
    norm_num [inputChoice,residueChoice] at he
    let z := raw (-1) ((history G hG 3 ω).state t)
      ((history G hG 3 ω).input t) ((history G hG 3 ω).pulse t)
    rw [target_formula]
    change 3 / 4 ≤ max (max z 0 / (1 + max z 0) - 1 / 10) 0
    apply target_lower (le_max_right _ _)
    have hm : z ≤ max z 0 := le_max_left _ _
    change |z - _| ≤ _ at he
    nlinarith [(abs_le.mp he).1]
  · intro t ht
    have he := raw_error G hG (hω 4) ht
    norm_num [inputChoice,residueChoice] at he
    let z := raw 0 ((history G hG 4 ω).state t)
      ((history G hG 4 ω).input t) ((history G hG 4 ω).pulse t)
    rw [target_formula]
    change max (max z 0 / (1 + max z 0) - 1 / 10) 0 ≤ 0
    apply target_upper (le_max_right _ _) (by norm_num)
    change |z| ≤ _ at he
    have hm : max z 0 ≤ 1 / 10 :=
      max_le (by linarith [(abs_le.mp he).2]) (by norm_num)
    nlinarith

set_option maxHeartbeats 2000000 in
-- The five complete dependent experiments need extra elaboration heartbeats.
/-- The fixed bar separates the actual rate interventions in opposite
directions, and separates two times of each continuing episode. -/
theorem read_verdicts {ω : Ω} (hω : ∀ j, TrialEnclosed G hG j ω) :
    1 / 2 < read G hG 0 ω 3 ∧ read G hG 1 ω 3 < 1 / 2 ∧
    read G hG 2 ω 3 < 1 / 2 ∧ 1 / 2 < read G hG 3 ω 3 ∧
    read G hG 0 ω 0 < 1 / 2 ∧ 1 / 2 < read G hG 4 ω 0 ∧
    read G hG 4 ω 3 < 1 / 2 := by
  have hh := targets G hG hω
  have hb (j : Fin 5) := abs_le.mp (activity_error (rate_positive j)
    (residueChoice j) (startChoice j) G hG (inputChoice j)
      (start_nonnegative j) (input_nonnegative j) (hω j) (by norm_num : (3 : ℝ) ∈ Icc 0 3))
  have hinit (j : Fin 5) := initial_activity (rate_positive j) (residueChoice j)
    (startChoice j) G hG (inputChoice j) (start_nonnegative j) (input_nonnegative j) ω
  have hi (j : Fin 5) := (history G hG j ω).target_integrable 0 (by norm_num : (0 : ℝ) ≤ 3)
  have hnu (j : Fin 5) : (history G hG j ω).data.activity.ν = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have hgain (j : Fin 5) : (history G hG j ω).data.activity.g = 1 / 10 := by
    change ((1 / 10 : ℚ) : ℝ) = 1 / 10
    norm_num
  have hzero (j : Fin 5) : (history G hG j ω).targetConv 0 3 =
      expConv 1 (startChoice j) ((history G hG j ω).target 0) 3 := by
    unfold PhysicalGlobalData.targetConv
    rw [hinit j,hnu j]
  have hlo0 := expConv_mono (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 3)
    (le_refl (0 : ℝ)) intervalIntegrable_const (hi 0) hh.1
  rw [convolution_constant (by norm_num : (0 : ℝ) < 1)] at hlo0
  have hup1 := convolution_late_upper (t := 3) (cut := 1 / 10) (start := 0)
    (a := 9 / 10) (b := 81 / 200) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hi 1)
    (fun t _ ↦ by
      have ht := (history G hG 1 ω).target_bounds 0 t |>.2.le
      rw [hgain 1] at ht
      linarith) hh.2.1
  have hup2 := expConv_mono (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 3)
    (le_refl (0 : ℝ)) (hi 2) intervalIntegrable_const hh.2.2.1
  rw [convolution_constant (by norm_num : (0 : ℝ) < 1)] at hup2
  have hlo3 := convolution_late_lower (t := 3) (cut := 1 / 10) (start := 0)
    (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (hi 3)
    (fun t _ ↦ (history G hG 3 ω).target_bounds 0 t |>.1) hh.2.2.2.1
  have hup4 := expConv_mono (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 3)
    (le_refl (4 / 5 : ℝ)) (hi 4) intervalIntegrable_const hh.2.2.2.2
  rw [convolution_constant (by norm_num : (0 : ℝ) < 1)] at hup4
  have hexp := exp_negative_bound (by norm_num : (0 : ℝ) ≤ 3)
  have hexp' := exp_negative_bound (by norm_num : (0 : ℝ) ≤ 3 - 1 / 10)
  have hnexp := Real.exp_pos (-(3 : ℝ))
  have hinit0 : read G hG 0 ω 0 = 0 := (hinit 0).trans (by norm_num [startChoice])
  have hinit4 : read G hG 4 ω 0 = 4 / 5 := (hinit 4).trans (by norm_num [startChoice])
  have hc (j : Fin 5) : (history G hG j ω).targetConv 0 3 =
      expConv 1 (if j = 4 then 4 / 5 else 0) ((history G hG j ω).target 0) 3 := by
    rw [hzero j]
    congr 1
    fin_cases j <;> norm_num [startChoice]
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
  have hb3 := hb 3; have hb4 := hb 4
  rw [hc 0] at hb0
  rw [hc 1] at hb1
  rw [hc 2] at hb2
  rw [hc 3] at hb3
  rw [hc 4] at hb4
  norm_num only [show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide,
    show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide, ite_false,
    ite_true] at hb0 hb1 hb2 hb3 hb4
  norm_num only [one_mul,neg_mul,mul_one,zero_mul,mul_zero,add_zero] at hlo0 hup1 hup2 hlo3 hup4
  change -(1 / 500000000) ≤ read G hG 0 ω 3 - _ ∧
    read G hG 0 ω 3 - _ ≤ 1 / 500000000 at hb0
  change -(1 / 500000000) ≤ read G hG 1 ω 3 - _ ∧
    read G hG 1 ω 3 - _ ≤ 1 / 500000000 at hb1
  change -(1 / 500000000) ≤ read G hG 2 ω 3 - _ ∧
    read G hG 2 ω 3 - _ ≤ 1 / 500000000 at hb2
  change -(1 / 500000000) ≤ read G hG 3 ω 3 - _ ∧
    read G hG 3 ω 3 - _ ≤ 1 / 500000000 at hb3
  change -(1 / 500000000) ≤ read G hG 4 ω 3 - _ ∧
    read G hG 4 ω 3 - _ ≤ 1 / 500000000 at hb4
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end
end MindFormal.A654StandardsWhole.History

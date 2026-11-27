import MindFormal.Example.A617PaperConsumers.FormationSmallPrefix

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem small_blank_dose {a t c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : SmallBox G a t c)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    (hstart : (G).x a 0 + (G).x a 1 ≤ 6 / 10) :
    (∫ s in a..t, (G).x s 0 + (G).x s 1) ≤ 19 / 1000 := by
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  have hh := small_quiet_activity_dose G ha hat hc.1
    (fun s hs i ↦ Q.noise s ⟨hs.1, hs.2.trans ht⟩ (.inr (.inl i)))
    (fun s hs ↦ small_quiet_targets Q ha hat ht R hs (hu s hs))
  have hlen : t - a ≤ horizon := by linarith only [ht, ha]
  have hp := mul_le_mul_of_nonneg_left hlen allowance_pos.le
  norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hp
  linarith only [hh, hp, hstart]

theorem small_blank_decay {a t c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : SmallBox G a t c)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0) :
    (G).x t 0 + (G).x t 1 ≤ ((G).x a 0 + (G).x a 1 + 4 * innovationAllowance) *
      Real.exp (-32 * (t - a)) + (25 / 2) * innovationAllowance := by
  exact small_quiet_activity_decay G ha hat allowance_pos.le
    (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).1
    (fun s hs i ↦ Q.noise s ⟨hs.1, hs.2.trans ht⟩ (.inr (.inl i)))
    (fun s hs ↦ small_quiet_targets Q ha hat ht R hs (hu s hs))

theorem small_blank_filters {a t c : ℝ} (ha : 0 ≤ a) (hat : a + 10 ≤ t)
    (ht : t ≤ horizon) (R : SmallBox G a t c)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    (hstart : (G).x a 0 + (G).x a 1 ≤ 6 / 10) (i : Fin 6) (hi : i.val < 2) :
    (G).x t i ≤ 1 / 10 ^ 10 ∧ (G).r t i () ≤ 1 / 10 ^ 8 := by
  have hx {s : ℝ} (hs : s ∈ Icc (a + 1) t) : (G).x s i ≤ 1 / 10 ^ 10 := by
    have has : a ≤ s := by linarith only [hs.1]
    have hh := small_blank_decay Q ha has (hs.2.trans ht) (R.window le_rfl hs.2)
      (fun r hr j hj ↦ hu r ⟨hr.1, hr.2.trans_le hs.2⟩ j hj)
    have he : Real.exp (-32 * (s - a)) ≤ 1 / 10 ^ 12 :=
      (Real.exp_le_exp.mpr (by linarith only [hs.1])).trans exp_neg_thirty.le
    have hentry : 0 ≤ (G).x a 0 + (G).x a 1 + 4 * innovationAllowance := by
      have h0 := (Q.caps a ⟨ha, has.trans (hs.2.trans ht)⟩ 0).1.1
      have h1 := (Q.caps a ⟨ha, has.trans (hs.2.trans ht)⟩ 1).1.1
      have hb := allowance_pos.le
      positivity
    have hp := mul_le_mul_of_nonneg_left he hentry
    have hcap : (G).x a 0 + (G).x a 1 + 4 * innovationAllowance ≤ 1 := by
      norm_num [innovationAllowance, deliveryAmplitude] at hstart ⊢
      linarith only [hstart]
    have hp' := mul_le_mul_of_nonneg_right hcap (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 12)
    have hsum : (G).x s i ≤ (G).x s 0 + (G).x s 1 := by
      have h0 := (Q.caps s ⟨ha.trans has, hs.2.trans ht⟩ 0).1.1
      have h1 := (Q.caps s ⟨ha.trans has, hs.2.trans ht⟩ 1).1.1
      have he : i = 0 ∨ i = 1 := by omega
      rcases he with rfl | rfl <;> linarith only [h0, h1]
    norm_num [innovationAllowance, deliveryAmplitude] at hh hp hp'
    linarith only [hh, hp, hp', hsum]
  have hxT := hx ⟨by linarith only [hat], le_rfl⟩
  refine ⟨hxT, ?_⟩
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  have hh := trace_upper_from G i () (by linarith only [ha] : 0 ≤ a + 1)
    (by linarith only [hat] : a + 1 ≤ t) (by rw [hc.2.2.2.1]; norm_num)
    (fun s hs ↦ hx hs)
  rw [hc.2.2.2.1] at hh
  have he : Real.exp (-10 * (t - (a + 1))) ≤ 1 / 10 ^ 12 :=
    (Real.exp_le_exp.mpr (by linarith only [hat])).trans exp_neg_thirty.le
  have he0 := (Real.exp_pos (-10 * (t - (a + 1)))).le
  have hr := (Q.caps (a + 1) ⟨by linarith only [ha], by linarith only [hat, ht]⟩ i).2.2
  change (G).r t i () ≤ 1 / 10 ^ 10 +
    ((G).r (a + 1) i () - 1 / 10 ^ 10) * Real.exp (-10 * (t - (a + 1))) at hh
  have hp := mul_le_mul_of_nonneg_right hr he0
  change (G).r t i () ≤ _
  nlinarith only [hh, he, he0, hp]

omit Q in
theorem small_aperture_dose {t a b : ℝ} (_ht : t ∈ Icc ready (horizon : ℝ))
    (R : SmallBox G ready t (301 / 1000)) (ha : ready ≤ a) (hab : a ≤ b)
    (hbt : b ≤ t) (hlen : b - a ≤ 3 / 10) :
    (∫ s in a..b, (G).x s 0 + (G).x s 1) ≤ 91 / 1000 := by
  have hc : Continuous (fun s ↦ (G).x s 0 + (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hh := intervalIntegral.integral_mono_on (μ := volume) hab
    (hc.intervalIntegrable a b) intervalIntegrable_const
    (fun s hs ↦ R.total s ⟨ha.trans hs.1, hs.2.trans hbt⟩)
  norm_num [intervalIntegral.integral_const, smul_eq_mul] at hh
  linarith only [hh, hlen]

theorem small_gap_dose {t a b : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : SmallBox G ready t (301 / 1000)) (ha : ready ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hu : ∀ r ∈ Ioo a b, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0) :
    (∫ s in a..b, (G).x s 0 + (G).x s 1) ≤ 95 / 10000 := by
  have ha0 : 0 ≤ a := (by norm_num [ready] : (0 : ℝ) ≤ ready).trans ha
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  have hh := small_quiet_activity_dose G ha0 hab hc.1
    (fun s hs i ↦ Q.noise s ⟨hs.1, hs.2.trans (hbt.trans ht.2)⟩ (.inr (.inl i)))
    (fun s hs ↦ small_quiet_targets Q ha0 hab (hbt.trans ht.2) (R.window ha hbt) hs (hu s hs))
  have hlen : b - a ≤ horizon := by linarith only [hbt, ht.2, ha0]
  have hp := mul_le_mul_of_nonneg_left hlen allowance_pos.le
  have hstart := R.total a ⟨ha, hab.trans hbt⟩
  norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hp
  linarith only [hh, hp, hstart]

/-- One uniform bill covers every prefix of every word, including words
whose later apertures are empty. Five actual calendar pieces suffice. -/
theorem small_query_dose {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : SmallBox G ready t (301 / 1000)) :
    (∫ s in ready..t, (G).x s 0 + (G).x s 1) ≤ 292 / 1000 := by
  let c1 := min t (aperture 0 + 3 / 10)
  let c2 := min t (aperture 1)
  let c3 := min t (aperture 1 + 3 / 10)
  let c4 := min t (aperture 2)
  have h01 : ready ≤ c1 := le_min ht.1 (by norm_num [aperture])
  have h12 : c1 ≤ c2 := min_le_min_left t (by dsimp [aperture]; linarith)
  have h23 : c2 ≤ c3 := min_le_min_left t (by linarith)
  have h34 : c3 ≤ c4 := min_le_min_left t (by dsimp [aperture]; linarith)
  have h4t : c4 ≤ t := min_le_left _ _
  have h1t := h12.trans (h23.trans (h34.trans h4t))
  have h2t := h23.trans (h34.trans h4t)
  have h3t := h34.trans h4t
  have h02 := h01.trans h12
  have h03 := h02.trans h23
  have h04 := h03.trans h34
  have d1 := small_aperture_dose ht R le_rfl h01 h1t
    (show c1 - ready ≤ 3 / 10 by
      have hh := min_le_right t (aperture 0 + 3 / 10)
      have he : aperture 0 = ready := by norm_num [aperture]
      rw [he] at hh
      change min t (aperture 0 + 3 / 10) - ready ≤ 3 / 10
      rw [he]
      linarith only [hh])
  have d2 := small_gap_dose Q ht R h01 h12 h2t (by
    intro r hr i hi
    exact query_gap_input Q ⟨h01.trans hr.1.le, hr.2.le.trans (h2t.trans ht.2)⟩
      0 (min_gap_member hr) i hi)
  have d3 := small_aperture_dose ht R h02 h23 h3t
    (show c3 - c2 ≤ 3 / 10 by
      have hh := min_cut_width (a := aperture 1) (b := aperture 1 + 3 / 10) (t := t)
        (by linarith)
      dsimp only [c2, c3]
      linarith only [hh])
  have d4 := small_gap_dose Q ht R h03 h34 h4t (by
    intro r hr i hi
    exact query_gap_input Q ⟨h03.trans hr.1.le, hr.2.le.trans (h4t.trans ht.2)⟩
      1 (min_gap_member hr) i hi)
  have d5 := small_aperture_dose ht R h04 h4t le_rfl
    (show t - c4 ≤ 3 / 10 by
      have hh := min_cut_width (a := aperture 2) (b := (horizon : ℝ)) (t := t)
        (by norm_num [aperture, ready, horizon])
      rw [min_eq_left ht.2] at hh
      norm_num [c4, aperture, ready, horizon] at hh ⊢
      exact hh)
  have hi (a b : ℝ) : IntervalIntegrable (fun s ↦ (G).x s 0 + (G).x s 1) volume a b :=
    (by unfold PhysicalGlobalData.x mindActivity; fun_prop :
      Continuous fun s ↦ (G).x s 0 + (G).x s 1).intervalIntegrable a b
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi ready c1) (hi c1 c2)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hi ready c2) (hi c2 c3)
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hi ready c3) (hi c3 c4)
  have e4 := intervalIntegral.integral_add_adjacent_intervals (hi ready c4) (hi c4 t)
  linarith only [d1, d2, d3, d4, d5, e1, e2, e3, e4]


end
end MindFormal.A617PaperConsumers.Formation

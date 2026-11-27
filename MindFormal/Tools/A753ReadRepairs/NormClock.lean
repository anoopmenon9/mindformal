import MindFormal.Tools.ReflectedOU.Exponential

set_option linter.style.header false
set_option linter.style.longLine false

/-! SE4's noise clock for a deterministic norm: `𝒱(z) = ∫₀^z e^{2νw}χ(w)² dw`. With `χ²` bounded and
`χ` bounded away from zero on each finite interval, the clock is continuous and grows at least
linearly on each finite interval; spliced at `H` with unit speed after it, it is an order
isomorphism of the time axis. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory intervalIntegral
open scoped NNReal

/-- SE4's noise clock `𝒱(z) = ∫₀^z e^{2νw}χ(w)² dw` for a deterministic norm `χ`. -/
def normClock (ν : ℝ) (χ : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..z, Real.exp (2 * ν * w) * χ w ^ 2

variable {ν : ℝ} {χ : ℝ → ℝ} {C : ℝ}

theorem clockRate_intervalIntegrable (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun w ↦ Real.exp (2 * ν * w) * χ w ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := Real.exp (2 * |ν| * b) * C)
    (by simp [Real.volume_Ioc]) ((by fun_prop : Measurable fun w ↦ Real.exp (2 * ν * w) *
      χ w ^ 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  have hw0 : 0 ≤ w := ha.trans hw.1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul _ (hC w hw0) (sq_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have : 2 * ν * w ≤ 2 * |ν| * w := by nlinarith [le_abs_self ν]
  nlinarith [abs_nonneg ν, hw.2]

theorem normClock_sub (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    normClock ν χ b - normClock ν χ a = ∫ w in a..b, Real.exp (2 * ν * w) * χ w ^ 2 := by
  unfold normClock
  exact integral_interval_sub_left (clockRate_intervalIntegrable hχ hC le_rfl (ha.trans hab))
    (clockRate_intervalIntegrable hχ hC le_rfl ha)

theorem normClock_zero : normClock ν χ 0 = 0 := by simp [normClock]

theorem normClock_lower (hν : 0 ≤ ν) (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    {c : ℝ} (hc : 0 < c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hlow : ∀ t ∈ Icc a b, c ≤ χ t) :
    c ^ 2 * (b - a) ≤ normClock ν χ b - normClock ν χ a := by
  rw [normClock_sub hχ hC ha hab]
  have h := integral_mono_on hab intervalIntegrable_const
    (clockRate_intervalIntegrable (ν := ν) hχ hC ha hab) (f := fun _ ↦ c ^ 2) (fun w hw ↦ by
      have hw0 : 0 ≤ w := ha.trans hw.1
      have h1 : 1 ≤ Real.exp (2 * ν * w) := Real.one_le_exp (by positivity)
      have h2 : c ^ 2 ≤ χ w ^ 2 := pow_le_pow_left₀ hc.le (hlow w hw) 2
      nlinarith [sq_nonneg (χ w)])
  simpa [mul_comm] using h

theorem normClock_upper (hν : 0 ≤ ν) (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    normClock ν χ b - normClock ν χ a ≤ Real.exp (2 * ν * T) * C * (b - a) := by
  rw [normClock_sub hχ hC ha hab]
  have h := integral_mono_on hab (clockRate_intervalIntegrable (ν := ν) hχ hC ha hab)
    intervalIntegrable_const (g := fun _ ↦ Real.exp (2 * ν * T) * C) (fun w hw ↦ by
      have hw0 : 0 ≤ w := ha.trans hw.1
      apply mul_le_mul _ (hC w hw0) (sq_nonneg _) (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by nlinarith [hw.2]))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem normClock_nonneg (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    {z : ℝ} (hz : 0 ≤ z) : 0 ≤ normClock ν χ z := by
  have h := normClock_sub (ν := ν) hχ hC le_rfl hz
  rw [normClock_zero, sub_zero] at h
  rw [h]
  exact integral_nonneg hz fun w _ ↦ by positivity

theorem normClock_mono (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : normClock ν χ a ≤ normClock ν χ b := by
  have h := normClock_sub (ν := ν) hχ hC ha hab
  have : 0 ≤ ∫ w in a..b, Real.exp (2 * ν * w) * χ w ^ 2 :=
    integral_nonneg hab fun w _ ↦ by positivity
  linarith

/-- The clock spliced at `H` with unit speed after it. -/
def extClock (ν : ℝ) (χ : ℝ → ℝ) (H : ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  (normClock ν χ (min (t : ℝ) H)).toNNReal + (t - H)

theorem extClock_coe (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C) (H t : ℝ≥0) :
    (extClock ν χ H t : ℝ) = normClock ν χ (min (t : ℝ) H) + max ((t : ℝ) - H) 0 := by
  unfold extClock
  rw [NNReal.coe_add, Real.coe_toNNReal _ (normClock_nonneg hχ hC (le_min t.coe_nonneg H.coe_nonneg)),
    NNReal.coe_sub_def]

theorem extClock_of_le (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C) {H t : ℝ≥0}
    (ht : t ≤ H) : (extClock ν χ H t : ℝ) = normClock ν χ t := by
  rw [extClock_coe hχ hC, min_eq_left (by exact_mod_cast ht),
    max_eq_right (by linarith [(show (t : ℝ) ≤ H by exact_mod_cast ht)]), add_zero]

theorem extClock_zero (H : ℝ≥0) : extClock ν χ H 0 = 0 := by
  simp [extClock, normClock]

theorem extClock_strictMono (hν : 0 ≤ ν) (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) :
    StrictMono (extClock ν χ H) := by
  intro s t hst
  rw [← NNReal.coe_lt_coe, extClock_coe hχ hC, extClock_coe hχ hC]
  have hst' : (s : ℝ) < t := by exact_mod_cast hst
  obtain ⟨c, hc, hcl⟩ := hlow H
  rcases le_total (t : ℝ) H with htH | htH
  · rw [min_eq_left htH, min_eq_left (hst'.le.trans htH),
      max_eq_right (show (t : ℝ) - H ≤ 0 by linarith),
      max_eq_right (show (s : ℝ) - H ≤ 0 by linarith)]
    have h := normClock_lower (ν := ν) hν hχ hC hc s.coe_nonneg hst'.le
      (fun w hw ↦ hcl w ⟨s.coe_nonneg.trans hw.1, hw.2.trans htH⟩)
    nlinarith [sq_pos_of_pos hc]
  · rw [min_eq_right htH, max_eq_left (show (0 : ℝ) ≤ (t : ℝ) - H by linarith)]
    rcases le_total (s : ℝ) H with hsH | hsH
    · rw [min_eq_left hsH, max_eq_right (show (s : ℝ) - H ≤ 0 by linarith)]
      have h := normClock_mono (ν := ν) hχ hC s.coe_nonneg hsH
      rcases eq_or_lt_of_le htH with heq | hlt
      · have : (s : ℝ) < H := heq ▸ hst'
        have h2 := normClock_lower (ν := ν) hν hχ hC hc s.coe_nonneg this.le
          (fun w hw ↦ hcl w ⟨s.coe_nonneg.trans hw.1, hw.2⟩)
        rw [← heq]
        nlinarith [sq_pos_of_pos hc]
      · linarith
    · rw [min_eq_right hsH, max_eq_left (show (0 : ℝ) ≤ (s : ℝ) - H by linarith)]
      linarith

theorem extClock_continuous (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    (H : ℝ≥0) : Continuous (extClock ν χ H) := by
  have hint : IntegrableOn (fun w ↦ Real.exp (2 * ν * w) * χ w ^ 2) (uIcc 0 (H : ℝ)) volume := by
    rw [uIcc_of_le H.coe_nonneg]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le H.coe_nonneg).mp
      (clockRate_intervalIntegrable hχ hC le_rfl H.coe_nonneg)
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  have hm : Continuous fun t : ℝ≥0 ↦ min (t : ℝ) H := by fun_prop
  have hmem (t : ℝ≥0) : min (t : ℝ) H ∈ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le H.coe_nonneg]
    exact ⟨le_min t.coe_nonneg H.coe_nonneg, min_le_right _ _⟩
  have hn : Continuous fun t : ℝ≥0 ↦ normClock ν χ (min (t : ℝ) H) :=
    hc.comp_continuous hm hmem
  unfold extClock
  exact (continuous_real_toNNReal.comp hn).add (continuous_id.sub continuous_const)

theorem extClock_surjective (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    (H : ℝ≥0) : Function.Surjective (extClock ν χ H) := by
  intro y
  have h1 : y ≤ extClock ν χ H (y + H) := by
    unfold extClock
    rw [add_tsub_cancel_right]
    exact le_add_self
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ y + H)
    (extClock_continuous (ν := ν) hχ hC H).continuousOn
    ⟨by rw [extClock_zero]; exact zero_le, h1⟩
  exact ⟨t, ht⟩

/-- The spliced clock as an order isomorphism of the time axis. -/
def extIso (hν : 0 ≤ ν) (hχ : Measurable χ) (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  StrictMono.orderIsoOfSurjective (extClock ν χ H) (extClock_strictMono hν hχ hC hlow H)
    (extClock_surjective hχ hC H)

end
end MindFormal.A753ReadRepairs

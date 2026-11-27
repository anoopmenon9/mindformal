import MindFormal.Example.A617PaperConsumers.FormationRetainedDose

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem retained_writer_abs {m xi r W E S : ℝ}
    (hm : 0 ≤ m ∧ m ≤ 101 / 10000) (hS : 0 ≤ S)
    (hx : 0 ≤ xi ∧ xi ≤ S) (hr : 0 ≤ r ∧ r ≤ 901 / 1000)
    (hw : 135 / 100 ≤ W ∧ W ≤ 145 / 100)
    (he : |E| ≤ 511 / 1000 + (145 / 100) * S) :
    |m * ((1 / 100) * r * E + (99 / 100) * xi * (r - W))| ≤
      (15 / 1000) * S + (6 / 100000) * r := by
  have hA := mul_le_mul_of_nonneg_left he hr.1
  have hRS := mul_le_mul_of_nonneg_right hr.2 hS
  have hB := mul_le_mul_of_nonneg_left
    (show W - r ≤ 145 / 100 by linarith only [hw.2, hr.1]) hx.1
  have hWr : 0 ≤ W - r := by linarith only [hw.1, hr.2]
  have hinner : |(1 / 100) * r * E + (99 / 100) * xi * (r - W)| ≤
      (145 / 100) * S + (511 / 100000) * r := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg hx.1,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100),
      abs_sub_comm r W, abs_of_nonneg hWr]
    nlinarith only [hA, hRS, hB, hx.2, hS]
  rw [abs_mul, abs_of_nonneg hm.1]
  have h1 := mul_le_mul_of_nonneg_left hinner hm.1
  have h2 := mul_le_mul_of_nonneg_right hm.2
    (show 0 ≤ (145 / 100) * S + (511 / 100000) * r from
      add_nonneg (mul_nonneg (by norm_num) hS) (mul_nonneg (by norm_num) hr.1))
  nlinarith only [h1, h2, hS, hr.1]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 1 w ω)
local notation "G" => fixedPath B hB 1 w ω
include Q

theorem retained_query_writer {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) {r : ℝ} (hr : r ∈ Icc ready t)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    |assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (i, j))| ≤
      (15 / 1000) * ((G).x r 0 + (G).x r 1) + (6 / 100000) * (G).r r j () := by
  have hr0 : 0 ≤ r := (by norm_num [ready] : (0 : ℝ) ≤ ready).trans hr.1
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨hr0, hr.2.trans ht.2⟩
  have hout := box_outside Q
    ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans ht.1, ht.2⟩ R.global
  have hp := prediction_block ((G).W r i) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout.2 r ⟨hr0, hr.2⟩ k hk).1)
    (fun k hk ↦ R.block r hr i k hi hk)
    (fun k _ ↦ R.global.absW r ⟨hr0, hr.2⟩ i k)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hrH i)
  have hu := query_input_bounds Q ⟨hr.1, hrH.2⟩ i hi
  have hq : 0 ≤ (G).pulse r i ∧ (G).pulse r i ≤ 1 := by
    have h := (G).pulse_mem r i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  have hS := add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
  have he : |actualError G i r| ≤ 511 / 1000 +
      (145 / 100) * ((G).x r 0 + (G).x r 1) := by
    rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 1 w) ω]
    apply abs_le.mpr
    norm_num [innovationAllowance, deliveryAmplitude] at hp hd
    constructor <;> linarith only [hp.1, hp.2, hd.1, hd.2, hu.1, hu.2, hq.1, hq.2, hS]
  have hxi : 0 ≤ (G).x r i ∧ (G).x r i ≤ (G).x r 0 + (G).x r 1 := by
    refine ⟨(Q.caps r hrH i).1.1, ?_⟩
    have hcases : i = 0 ∨ i = 1 := by omega
    have h0 := (Q.caps r hrH 0).1.1
    have h1 := (Q.caps r hrH 1).1.1
    rcases hcases with rfl | rfl <;> linarith only [h0, h1]
  rw [relation_drift]
  exact retained_writer_abs
    (gain_cap (B := B) (hB := hB) (stage := 1) (w := w) (ω := ω) r)
    hS hxi (Q.caps r hrH j).2 (R.block r hr i j hi hj) he

/-- The entire finite retained-word query changes each AB relation by
less than .0135, uniformly in the native focus history. -/
theorem retained_query_variation {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    |(G).W t i j - (G).W ready i j| < 135 / 10000 := by
  have hcS : Continuous (fun s ↦ (G).x s 0 + (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hcr : Continuous (fun s ↦ (G).r s j ()) := by
    unfold PhysicalGlobalData.r mindTrace
    fun_prop
  have hD := physicalGlobal_drift_coordinate_integrable G (.inl (i, j))
    (by norm_num [ready]) ht.1
  have hBs : IntervalIntegrable (fun s ↦ (15 / 1000) * ((G).x s 0 + (G).x s 1))
      volume ready t := (hcS.const_mul (15 / 1000)).intervalIntegrable ready t
  have hBr : IntervalIntegrable (fun s ↦ (6 / 100000) * (G).r s j ())
      volume ready t := (hcr.const_mul (6 / 100000)).intervalIntegrable ready t
  have hI := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.1).trans
    (intervalIntegral.integral_mono_on (μ := volume) ht.1 hD.abs (hBs.add hBr)
      (fun s hs ↦ retained_query_writer Q ht R hs i j hi hj))
  rw [intervalIntegral.integral_add hBs hBr,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  have hS := retained_query_dose Q ht R
  have hrate := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 1 w) ω).2.2.2.1
  have hrdose := trace_activity_dose G j (by norm_num [ready]) ht.1 hrate
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
    ((by unfold PhysicalGlobalData.x mindActivity; fun_prop :
      Continuous fun s ↦ (G).x s j).intervalIntegrable ready t)
    (hcS.intervalIntegrable ready t) (by
      intro s hs
      have h0 := (Q.caps s
        ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans hs.1, hs.2.trans ht.2⟩ 0).1.1
      have h1 := (Q.caps s
        ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans hs.1, hs.2.trans ht.2⟩ 1).1.1
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl <;> linarith only [h0, h1])
  have hentry := (retained_start_filters Q j hj).2
  have hn0 := Q.noise ready ⟨by norm_num [ready], ht.1.trans ht.2⟩ (.inl (i, j))
  have hn1 := Q.noise t ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans ht.1, ht.2⟩
    (.inl (i, j))
  simp only [billedRow] at hn0 hn1
  have hnoise := (abs_sub _ _).trans (add_le_add hn1 hn0)
  have hinc := physicalGlobal_increment G (.inl (i, j)) rfl (by norm_num [ready]) ht.1
  change (G).W t i j - (G).W ready i j = _ at hinc
  rw [hinc]
  apply (abs_add_le _ _).trans_lt
  norm_num [innovationAllowance, deliveryAmplitude] at hnoise
  linarith only [hI, hS, hrdose, hmono, hentry, hnoise]

end
end MindFormal.A617PaperConsumers.Formation

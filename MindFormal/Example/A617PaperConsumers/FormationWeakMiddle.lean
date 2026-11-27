import MindFormal.Example.A617PaperConsumers.FormationWeakClosure

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem exp_neg_three : Real.exp (-3) < (1 / 20 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le PageBank.exp_neg_one_bound.le 3
  have he : Real.exp (-3) = Real.exp (-1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact h.trans_lt (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 2 w ω)
local notation "G" => fixedPath B hB 2 w ω
include Q

theorem weak_sharp_forcing {t : ℝ} (ht : t ∈ Icc (5001 : ℝ) 14000)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    ProjectedHistory.loss G i t * 0 ≤ receivingForcing G i j t ∧
      receivingForcing G i j t ≤ ProjectedHistory.loss G i t * (45 / 100) := by
  have htW : t ∈ Icc (5000 : ℝ) 14000 := ⟨by linarith only [ht.1], ht.2⟩
  have R := weak_preparation_box Q htW
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
  have he := (weak_prefix_loads Q htW R ⟨htW.1, le_rfl⟩ i hi).2
  have hxi := (weak_filter_lower Q ht R i hi).1
  have hrj := (weak_filter_upper Q htW R ⟨htW.1, le_rfl⟩ j hj).2
  have hx0 := (Q.caps t htH i).1.1
  have hr0 := (Q.caps t htH j).2.1
  have hl := mul_nonneg
    (show 0 ≤ actualError G i t + 99 * (G).x t i by linarith only [he.1, hxi]) hr0
  have hE := mul_le_mul he.2 hrj hr0 (by norm_num : (0 : ℝ) ≤ 511 / 1000)
  have hxr := mul_le_mul_of_nonneg_left hrj hx0
  apply forcing_band deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
  · simpa only [mul_zero] using hl
  · nlinarith only [hE, hxr, hxi]

/-- The original continuing relation is already below .5 after 5,500
weak units. This also gives the source's coarser .67 comparison. -/
theorem weak_middle_relations {t : ℝ} (ht : t ∈ Icc (10500 : ℝ) 14000)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    -(1 / 1000 : ℝ) ≤ (G).W t i j ∧ (G).W t i j < 1 / 2 := by
  have htW : t ∈ Icc (5000 : ℝ) 14000 := ⟨by linarith only [ht.1], ht.2⟩
  have h1t : 5001 ≤ t := by linarith only [ht.1]
  have R := weak_preparation_box Q htW
  have hstart := weak_relation_onset Q (show (5001 : ℝ) ∈ Icc (5000 : ℝ) 5001 by norm_num)
    (R.restrict h1t) i j hi hj
  have hh := phase_receiving_band Q i j (by norm_num) h1t
    (ht.2.trans (by norm_num [horizon]))
    (fun s hs ↦ weak_sharp_forcing Q ⟨hs.1, hs.2.trans ht.2⟩ i j hi hj)
  have hr := phase_retention_bounds (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω) i h1t
  have he := phase_retention_exp (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω)
    i (by norm_num : (0 : ℝ) ≤ 5001) h1t (by norm_num : (0 : ℝ) ≤ 7 / 100)
    (fun s hs ↦ (weak_filter_lower Q ⟨hs.1, hs.2.trans ht.2⟩ (R.restrict hs.2) i hi).1)
  have hsmall : phaseRetention G i 5001 t ≤ 1 / 20 :=
    he.trans ((Real.exp_le_exp.mpr (by linarith only [ht.1])).trans exp_neg_three.le)
  have hp0 := mul_nonneg (show 0 ≤ (G).W 5001 i j by linarith only [hstart.1]) hr.1
  have hp1 := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ (G).W 5001 i j - 45 / 100 by linarith only [hstart.1])
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  constructor <;> linarith only [hh.1, hh.2, hp0, hp1, hstart.2]

theorem weak_late_targets {t : ℝ} (ht : t ∈ Icc (10500 : ℝ) 14000)
    (i : Fin 6) (hi : i.val < 2) :
    11 / 100 ≤ (G).target i t ∧ (G).target i t ≤ 29 / 100 := by
  have htW : t ∈ Icc (5000 : ℝ) 14000 := ⟨by linarith only [ht.1], ht.2⟩
  have R := weak_preparation_box Q htW
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
  have hout := box_outside Q htH R.global
  have hload (j : Fin 6) (hj : j.val < 2) :
      4993 / 10000 ≤ (G).J t j ∧ (G).J t j ≤ 813 / 1000 := by
    refine ⟨(weak_prefix_loads Q htW R ⟨htW.1, le_rfl⟩ j hj).1.1, ?_⟩
    have hp := prediction_block ((G).W t j) ((G).x t) (by norm_num : (0 : ℝ) ≤ 401 / 100)
      (fun k ↦ (Q.caps t htH k).1.1)
      (fun k hk ↦ (hout.2 t ⟨htH.1, le_rfl⟩ k hk).1)
      (fun k hk ↦ ⟨(weak_middle_relations Q ht j k hj hk).1,
        (weak_middle_relations Q ht j k hj hk).2.le⟩)
      (fun k _ ↦ R.global.absW t ⟨htH.1, le_rfl⟩ j k)
    have hd := drive_small_values delivery_pos.le ((G).input_nonneg t j)
      ((G).pulse_mem t j) ((G).v t j) (Q.values t htH j)
    have hu := weak_input Q htW j hj
    rw [hu] at hd
    have hq : (G).pulse t j ≤ 1 := by
      have h := (G).pulse_mem t j
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h <;> simp [h]
    have hpres := (Q.caps t htH j).2.2
    have hS := R.total t ⟨htW.1, le_rfl⟩
    rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω, hu]
    apply max_le ?_ (by norm_num)
    norm_num [innovationAllowance, deliveryAmplitude] at hp hd
    linarith only [hp.2, hd.2, hq, hpres, hS]
  apply strong_target_from_loads deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω hload
    (outside_load_small Q htH
      (fun j hj ↦ outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
        htH.1 R.global.quiet ⟨htH.1, le_rfl⟩ j hj)
      (R.global.outsideW t ⟨htH.1, le_rfl⟩))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i hi

end
end MindFormal.A617PaperConsumers.Formation

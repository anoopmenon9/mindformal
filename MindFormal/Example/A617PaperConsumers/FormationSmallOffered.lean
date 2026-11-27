import MindFormal.Example.A617PaperConsumers.FormationSmallUnoffered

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

theorem small_unoffered_sharp_load (hs : stage ≠ 1) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) :
    (G).J t (letter (other (w.2 j))) ≤ 1033 / 10000 := by
  have hab := aperture_bounds w j
  have htq : t ∈ Icc ready (horizon : ℝ) := ⟨hab.1.trans ht.1, ht.2.trans hab.2⟩
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans htq.1, htq.2⟩
  have R := small_complete_query Q hs htq
  let i := letter (other (w.2 j))
  have hout := (box_outside Q htH R.global).2 t ⟨htH.1, le_rfl⟩
  have hp := prediction_block ((G).W t i) ((G).x t) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps t htH k).1.1) (fun k hk ↦ (hout k hk).1)
    (fun k hk ↦ ⟨R.global.lower t ⟨htH.1, le_rfl⟩ i k,
      R.upper t ⟨htq.1, le_rfl⟩ i k (other (w.2 j)).isLt hk⟩)
    (fun k _ ↦ R.global.absW t ⟨htH.1, le_rfl⟩ i k)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg t i)
    ((G).pulse_mem t i) ((G).v t i) (Q.values t htH i)
  have hq : (G).pulse t i = 0 := small_unoffered_pulse Q hs j ht
  have hu : (G).input t i = 0 := by
    rw [aperture_input Q j ht, ite_eq_right (other_ne _)]
  rw [hq, hu] at hd
  have hr := (Q.caps t htH i).2.2
  have hsum := R.total t ⟨htq.1, le_rfl⟩
  rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
  change max (drive ((G).input t i) ((G).pulse t i) ((G).v t i) +
    (G).r t i () / 1000 + ∑ k, (G).W t i k * (G).x t k) 0 ≤ _
  rw [hu, hq]
  apply max_le ?_ (by norm_num)
  norm_num [innovationAllowance, deliveryAmplitude] at hd hp
  linarith only [hd.2, hp.2, hr, hsum]

theorem small_offered_target (hs : stage ≠ 1) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) :
    421 / 2000 ≤ (G).target (letter (w.2 j)) t := by
  have hab := aperture_bounds w j
  have htq : t ∈ Icc ready (horizon : ℝ) := ⟨hab.1.trans ht.1, ht.2.trans hab.2⟩
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans htq.1, htq.2⟩
  have R := small_complete_query Q hs htq
  have ho := small_offered_load Q hs j ht (small_unoffered_activity Q hs j ht)
  have hu := small_unoffered_sharp_load Q hs j ht
  have hout := outside_load_small Q htH
    (outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
      htH.1 R.global.quiet ⟨htH.1, le_rfl⟩)
    (R.global.outsideW t ⟨htH.1, le_rfl⟩)
  have hp : pool 1 ((G).J t) ≤ 1 + (G).J t (letter (w.2 j)) + 1033 / 10000 + 4 / 1000 := by
    have hpair := pair_letter_sum ((G).J t) (w.2 j)
    rw [pool_six]
    linarith only [hpair, hu, hout 2 (by norm_num), hout 3 (by norm_num),
      hout 4 (by norm_num), hout 5 (by norm_num)]
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  change 421 / 2000 ≤ normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J t) _
  rw [hc.2.1, hc.2.2.1]
  apply (full_target_ge ((G).J t) (by norm_num)
    (fun k ↦ (G).data.transform.nonneg _) (by norm_num) _).mpr
  norm_num [innovationAllowance, deliveryAmplitude] at ho
  linarith only [ho, hp]

theorem small_offered_active (hs : stage ≠ 1) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val + 1 / 20) (aperture j.val + 3 / 10)) :
    209 / 1000 < (G).x t (letter (w.2 j)) := by
  have hh := aperture_lower Q j (w.2 j) le_rfl ht
    (by norm_num : (0 : ℝ) ≤ 421 / 2000) (by norm_num : (421 / 2000 : ℝ) ≤ 1)
    (fun s hs' ↦ small_offered_target Q hs j ⟨hs'.1.le, hs'.2.trans ht.2⟩)
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh]

theorem small_offered_read (hs : stage ≠ 1) (j : Fin w.1.val) :
    21 / 100 < (G).x (aperture j.val + 3 / 10) (letter (w.2 j)) := by
  have hab := aperture_bounds w j
  have ha : 0 ≤ aperture j.val :=
    (by norm_num [ready] : (0 : ℝ) ≤ ready).trans hab.1
  have hh := activity_original_band G (letter (w.2 j)) ha (by linarith :
      aperture j.val ≤ aperture j.val + 3 / 10)
    (by norm_num : (0 : ℝ) ≤ 421 / 2000) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (421 / 2000 : ℝ) ≤ 1) allowance_pos.le
    (fun s hs' ↦ ⟨small_offered_target Q hs j ⟨hs'.1.le, hs'.2⟩,
      ((G).target_bounds _ _).2.le.trans (by linarith only [(G).data.activity.g_pos])⟩)
    (fun s hs' ↦ Q.noise s ⟨ha.trans hs'.1, hs'.2.trans hab.2⟩
      (.inr (.inl (letter (w.2 j)))))
  have hν := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).1
  rw [hν] at hh
  have hx := (Q.caps (aperture j.val) ⟨ha, (by linarith only [hab.2])⟩
    (letter (w.2 j))).1.1
  have he : Real.exp (-100 * (aperture j.val + 3 / 10 - aperture j.val)) ≤ 1 / 10 ^ 12 := by
    convert exp_neg_thirty.le using 1; congr 1; ring
  have he0 := (Real.exp_pos (-100 * (aperture j.val + 3 / 10 - aperture j.val))).le
  dsimp only [referenceActivity, PhysicalGlobalData.x] at hh hx ⊢
  norm_num [innovationAllowance, deliveryAmplitude] at hh he he0
  nlinarith only [hh.1, hx, he, he0]

end
end MindFormal.A617PaperConsumers.Formation

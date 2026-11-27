import MindFormal.Example.A617PaperConsumers.FormationWeakWriters

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 2 w ω)
local notation "G" => fixedPath B hB 2 w ω
include Q

theorem weak_C_drift {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) {r : ℝ} (hr : r ∈ Icc (5000 : ℝ) t)
    (j : Fin 6) (hj : j.val < 2) :
    assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (2, j)) ≤
      7 / 50000 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
  have hr0 : r ∈ Icc (0 : ℝ) t := ⟨by linarith only [hr.1], hr.2⟩
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨hr0.1, hr.2.trans htH.2⟩
  have hout := box_outside Q htH R.global
  have hp := prediction_block ((G).W r 2) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout.2 r hr0 k hk).1)
    (fun k _ ↦ abs_le.mp (R.global.absW r hr0 2 k))
    (fun k _ ↦ R.global.absW r hr0 2 k)
  have hq := outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
    htH.1 R.global.quiet hr0 2 (by norm_num)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg r 2)
    ((G).pulse_mem r 2) ((G).v r 2) (Q.values r hrH 2)
  rw [hq] at hd
  have hu := Q.outside_input r hrH 2 (by norm_num)
  have hE : actualError G 2 r ≤ 2411 / 1000 := by
    rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω, hq]
    have hS := R.total r hr
    norm_num [innovationAllowance, deliveryAmplitude] at hp hd hu
    linarith only [hp.1, hd.2, hu, hS]
  have hpres := (weak_filter_upper Q ht R hr j hj).2
  have hrn := (Q.caps r hrH j).2.1
  have hx := (hout.2 r hr0 2 (by norm_num)).1
  have hx0 := (Q.caps r hrH 2).1.1
  have hw := R.global.lower r hr0 2 j
  have hA := mul_le_mul hE hpres hrn (by norm_num : (0 : ℝ) ≤ 2411 / 1000)
  have hsmall := mul_le_mul_of_nonneg_left
    (show (G).r r j () - (G).W r 2 j ≤ 401 / 1000 + 401 / 100 by
      linarith only [hpres, hw]) hx0
  have hbinding : (G).x r 2 * ((G).r r j () - (G).W r 2 j) ≤
      2 * innovationAllowance * (401 / 1000 + 401 / 100) := by
    nlinarith only [hsmall, hx]
  have hm := gain_cap (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω) r
  have hsum : (1 / 100) * (G).r r j () * actualError G 2 r +
      (99 / 100) * (G).x r 2 * ((G).r r j () - (G).W r 2 j) ≤ 1 / 100 := by
    norm_num [innovationAllowance, deliveryAmplitude] at hbinding
    nlinarith only [hA, hbinding]
  have hh := mul_le_mul_of_nonneg_left hsum hm.1
  rw [relation_drift]
  change (G).gain r * ((1 / 100) * (G).r r j () * actualError G 2 r +
    (99 / 100) * (G).x r 2 * ((G).r r j () - (G).W r 2 j)) ≤ _
  nlinarith only [hh, hm.2]

/-- The full receiving C writer remains negative throughout rehearsal.
The bound is stronger than the source's negative-row clearance. -/
theorem weak_C_upper {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) (j : Fin 6) (hj : j.val < 2) :
    (G).W t 2 j < -(6 / 100 : ℝ) := by
  have hh := coordinate_upper_face G (.inl (2, j)) rfl (by norm_num) ht.1
    (weak_start_C Q j hj)
    (fun s hs ↦ Q.noise s
      ⟨by linarith only [hs.1], hs.2.trans (ht.2.trans (by norm_num [horizon]))⟩ (.inl (2, j)))
    (fun _ ↦ 7 / 50000) intervalIntegrable_const (fun _ _ ↦ by norm_num)
    (fun s hs _ ↦ weak_C_drift Q ht R hs j hj)
  change (G).W t 2 j ≤ _ at hh
  norm_num [intervalIntegral.integral_const, smul_eq_mul, innovationAllowance,
    deliveryAmplitude] at hh
  linarith only [hh, ht.2]

theorem weak_outside_upper {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) (i : Fin 6) (hi : 2 ≤ i.val) (j : Fin 6) :
    (G).W t i j < 1 / 10 ^ 6 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
  by_cases hj : j.val < 2
  · by_cases hi2 : i = 2
    · subst i
      exact (weak_C_upper Q ht R j hj).trans (by norm_num)
    · have hout := box_outside Q htH R.global
      have hh := quiet_rows_small Q htH
        (fun s hs k hk ↦ (hout.2 s hs k (by omega)).1)
        (fun s hs k hk ↦ outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos
          fixed_noise_pos B hB
          (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
          htH.1 R.global.quiet hs k (by omega)) i (by omega) j
      exact ((le_abs_self _).trans hh).trans_lt (by norm_num)
  · exact box_quiet_columns Q htH R.global i j (by omega)

theorem weak_all_upper {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) (i j : Fin 6) : (G).W t i j < 401 / 100 := by
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · exact (R.block t ⟨ht.1, le_rfl⟩ i j hi hj).2.trans_lt (by norm_num)
    · exact (box_quiet_columns Q
        ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
        R.global i j (by omega)).trans (by norm_num)
  · exact (weak_outside_upper Q ht R i (by omega) j).trans (by norm_num)

theorem weak_all_lower {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) (i j : Fin 6) : -(401 / 100 : ℝ) < (G).W t i j := by
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · exact (by norm_num : -(401 / 100 : ℝ) < -(1 / 1000)).trans_le
        (R.block t ⟨ht.1, le_rfl⟩ i j hi hj).1
    · exact box_lower_inactive Q
        ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
        R.global i j (Or.inr (by omega))
  · exact box_lower_inactive Q
      ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
      R.global i j (Or.inl (by omega))

end
end MindFormal.A617PaperConsumers.Formation

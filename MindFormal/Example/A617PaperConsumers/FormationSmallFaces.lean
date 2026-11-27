import MindFormal.Example.A617PaperConsumers.FormationSmallWriter
import MindFormal.Example.A617PaperConsumers.FormationSmallC
import MindFormal.Example.A617PaperConsumers.FormationSmallEntry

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

theorem small_C_budget {a t c u : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (R : SmallBox G a t c) (j : Fin 6) (hstart : (G).W a 2 j ≤ u) :
    (G).W t 2 j ≤ u + (1 / 2500) * (∫ s in a..t, (G).x s 0 + (G).x s 1) +
      (t - a) * deliveryAmplitude + 2 * innovationAllowance := by
  have hSc : Continuous (fun s ↦ (G).x s 0 + (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hiS : IntervalIntegrable (fun s ↦ (1 / 2500) * ((G).x s 0 + (G).x s 1))
      volume a t := (hSc.const_mul (1 / 2500)).intervalIntegrable a t
  have hh := coordinate_upper_face G (.inl (2, j)) rfl ha hat hstart
    (fun s hs ↦ Q.noise s ⟨ha.trans hs.1, hs.2.trans ht⟩ (.inl (2, j)))
    (fun s ↦ (1 / 2500) * ((G).x s 0 + (G).x s 1) + deliveryAmplitude)
    (hiS.add intervalIntegrable_const) (by
      intro s hs
      have h0 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 0).1.1
      have h1 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 1).1.1
      have he := delivery_pos.le
      positivity)
    (fun s hs _ ↦ small_C_drift Q ha hat ht R.global hs j)
  change (G).W t 2 j ≤ _ at hh
  rw [intervalIntegral.integral_add hiS intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hh
  simpa only [add_assoc] using hh

theorem small_AB_upper {a t c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (E : SmallSeed G a) (R : SmallBox G a t c)
    (hdose : (∫ s in a..t, (G).x s 0 + (G).x s 1) ≤ 3 / 10)
    (hu : ∀ r ∈ Icc a t, ∀ i : Fin 6, i.val < 2 → (G).input r i ≤ 1 / 2)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) : (G).W t i j < 34 / 100 := by
  have hh := small_AB_upper_budget Q ha hat ht R i j hi hj
    (by norm_num) (E.upper i j hi hj) (fun r hr ↦ hu r hr i hi)
  have hr := (Q.caps a ⟨ha, hat.trans ht⟩ j).2.2
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh, hdose, hr]

theorem small_AB_lower {a t c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (E : SmallSeed G a) (R : SmallBox G a t c)
    (hdose : (∫ s in a..t, (G).x s 0 + (G).x s 1) ≤ 3 / 10)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) : -(401 / 100 : ℝ) < (G).W t i j := by
  have hh := small_AB_lower_budget Q ha hat ht R i j hi hj
    (by norm_num) (E.lower i j hi hj)
  have hlen : t - a ≤ horizon := by linarith only [ht, ha]
  norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hlen
  linarith only [hh, hdose, hlen]

theorem small_outside_upper {a t c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (E : SmallSeed G a) (R : SmallBox G a t c)
    (hdose : (∫ s in a..t, (G).x s 0 + (G).x s 1) ≤ 3 / 10)
    (i : Fin 6) (hi : 2 ≤ i.val) (j : Fin 6) : (G).W t i j < 1 / 10 ^ 6 := by
  have htH : t ∈ Icc (0 : ℝ) horizon := ⟨ha.trans hat, ht⟩
  by_cases hj : j.val < 2
  · by_cases hi2 : i = 2
    · subst i
      have hh := small_C_budget Q ha hat ht R j (E.C j hj)
      have hlen : t - a ≤ horizon := by linarith only [ht, ha]
      have hp := mul_le_mul_of_nonneg_left hlen delivery_pos.le
      norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hp
      linarith only [hh, hdose, hp]
    · have hout := box_outside Q htH R.global
      have hh := quiet_rows_small Q htH
        (fun s hs k hk ↦ (hout.2 s hs k (by omega)).1)
        (fun s hs k hk ↦ outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos
          fixed_noise_pos B hB
          (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
          htH.1 R.global.quiet hs k (by omega)) i (by omega) j
      exact ((le_abs_self _).trans hh).trans_lt (by norm_num)
  · exact box_quiet_columns Q htH R.global i j (by omega)

theorem small_all_lower {a t c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (E : SmallSeed G a) (R : SmallBox G a t c)
    (hdose : (∫ s in a..t, (G).x s 0 + (G).x s 1) ≤ 3 / 10)
    (i j : Fin 6) : -(401 / 100 : ℝ) < (G).W t i j := by
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · exact small_AB_lower Q ha hat ht E R hdose i j hi hj
    · exact box_lower_inactive Q ⟨ha.trans hat, ht⟩ R.global i j (Or.inr (by omega))
  · exact box_lower_inactive Q ⟨ha.trans hat, ht⟩ R.global i j (Or.inl (by omega))

end
end MindFormal.A617PaperConsumers.Formation

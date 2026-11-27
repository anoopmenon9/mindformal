import MindFormal.Example.A617PaperConsumers.FormationRetainedWriter

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 1 w ω)
local notation "G" => fixedPath B hB 1 w ω
include Q

theorem retained_start_C (j : Fin 6) (hj : j.val < 2) :
    (G).W ready 2 j ≤ -(1329 / 1000 : ℝ) := by
  apply quiet_C_upper Q (by norm_num) (by norm_num [ready])
    (by norm_num [ready, horizon]) (retained_start_box Q) ?_
    (strong_endpoint_total Q (by decide)) j
    (strong_C_upper_sharp Q (by norm_num) (by decide) (strong_preparation_box Q (by decide)) j hj)
  intro r hr k hk
  exact blank_input Q (by norm_num [ready]) le_rfl le_rfl (Or.inl (by decide)) hr k hk

theorem retained_query_C {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) (j : Fin 6) (hj : j.val < 2) : (G).W t 2 j < -1 := by
  have hx0 : Continuous (fun s ↦ (G).x s 0) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hx1 : Continuous (fun s ↦ (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hi : IntervalIntegrable (fun s ↦ (1 / 2500) * ((G).x s 0 + (G).x s 1))
      volume ready t := ((hx0.add hx1).const_mul (1 / 2500)).intervalIntegrable ready t
  have ha0 : 0 ≤ ready := by norm_num [ready]
  have hh := coordinate_upper_face G (.inl (2, j)) rfl ha0 ht.1 (retained_start_C Q j hj)
    (fun s hs ↦ Q.noise s ⟨ha0.trans hs.1, hs.2.trans ht.2⟩ (.inl (2, j)))
    (fun s ↦ (1 / 2500) * ((G).x s 0 + (G).x s 1) + deliveryAmplitude)
    (hi.add intervalIntegrable_const) (by
      intro s hs
      have h0 := (Q.caps s ⟨ha0.trans hs.1, hs.2.trans ht.2⟩ 0).1.1
      have h1 := (Q.caps s ⟨ha0.trans hs.1, hs.2.trans ht.2⟩ 1).1.1
      have he := delivery_pos.le
      positivity)
    (fun s hs _ ↦ quiet_C_drift Q ha0 ht.1 ht.2 R hs j)
  change (G).W t 2 j ≤ _ at hh
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hh
  have hdose := retained_query_dose Q ht R
  have hlen : t - ready ≤ horizon := by linarith only [ht.2, ha0]
  have hp := mul_le_mul_of_nonneg_left hlen delivery_pos.le
  norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hp
  linarith only [hh, hdose, hp]

theorem retained_query_AB {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    135 / 100 < (G).W t i j ∧ (G).W t i j < 145 / 100 := by
  have hh := retained_query_variation Q ht R i j hi hj
  have hstart := retained_start_relations Q i j hi hj
  constructor <;> linarith only [(abs_lt.mp hh).1, (abs_lt.mp hh).2, hstart.1, hstart.2]

theorem retained_all_upper {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) (i j : Fin 6) : (G).W t i j < strongCap i j := by
  have ht0 : 0 ≤ t := (by norm_num [ready] : (0 : ℝ) ≤ ready).trans ht.1
  have htH : t ∈ Icc (0 : ℝ) horizon := ⟨ht0, ht.2⟩
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · have hh := (R.block t ⟨ht.1, le_rfl⟩ i j hi hj).2
      simp only [strongCap, hi, hj, and_self, ite_true]
      exact hh.trans_lt (by norm_num)
    · have hn : ¬ (i = 2 ∧ j.val < 2) := by omega
      simpa only [strongCap, hi, hj, and_false, ite_false, hn] using
        box_quiet_columns Q htH R.global i j (by omega)
  by_cases hj : j.val < 2
  · by_cases hi2 : i = 2
    · subst i
      simpa only [strongCap, hi, hj, false_and, ite_false, true_and, ite_true] using
        retained_query_C Q ht R j hj
    · have hout := box_outside Q htH R.global
      have hh := quiet_rows_small Q htH
        (fun s hs k hk ↦ (hout.2 s hs k (by omega)).1)
        (fun s hs k hk ↦ outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos
          fixed_noise_pos B hB
          (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 1 w) ω
          ht0 R.global.quiet hs k (by omega)) i (by omega) j
      have hcap : strongCap i j = 1 / 10 ^ 6 := by simp [strongCap, hi, hi2]
      rw [hcap]
      exact ((le_abs_self _).trans hh).trans_lt (by norm_num)
  · have hn : ¬ (i = 2 ∧ j.val < 2) := by omega
    simpa only [strongCap, hi, hj, false_and, and_false, ite_false, hn] using
      box_quiet_columns Q htH R.global i j (by omega)

theorem retained_all_lower {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : QuietBox G ready t) (i j : Fin 6) : -(401 / 100 : ℝ) < (G).W t i j := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans ht.1, ht.2⟩
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · exact (by norm_num : -(401 / 100 : ℝ) < 135 / 100).trans_le
        (R.block t ⟨ht.1, le_rfl⟩ i j hi hj).1
    · exact box_lower_inactive Q htH R.global i j (Or.inr (by omega))
  · exact box_lower_inactive Q htH R.global i j (Or.inl (by omega))

end
end MindFormal.A617PaperConsumers.Formation

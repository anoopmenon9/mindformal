import MindFormal.Example.A617PaperConsumers.FormationStrongFaces

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

namespace StrongBox
variable {G : PhysicalGlobalData 6 2 Unit Unit} {t : ℝ} (R : StrongBox G t)
include R

theorem restrict {s : ℝ} (hs : s ≤ t) : StrongBox G s := by
  exact {
    lower := fun r hr i j ↦ R.lower r ⟨hr.1, hr.2.trans hs⟩ i j
    upper := fun r hr i j ↦ R.upper r ⟨hr.1, hr.2.trans hs⟩ i j
    quiet := fun r hr i hi ↦ R.quiet r ⟨hr.1, hr.2.trans hs⟩ i hi }
end StrongBox

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω}
local notation "G" => fixedPath B hB stage w ω

theorem receiver_drift (t : ℝ) (i j : Fin 6) :
    assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) (.inl (i, j)) =
      receivingForcing G i j t - ProjectedHistory.loss G i t * (G).W t i j := by
  rw [relation_drift,
    receiving_forcing_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω,
    receiving_loss_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
  change (G).gain t * ((1 / 100) * (G).r t j () * actualError G i t +
    (99 / 100) * (G).x t i * ((G).r t j () - (G).W t i j)) = _
  ring

theorem fixed_loss_nonneg (t : ℝ) (i : Fin 6) : 0 ≤ ProjectedHistory.loss G i t := by
  rw [receiving_loss_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
  have hm := (gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) t).1
  have hx : 0 ≤ (G).x t i := ((G).realPath t).property.1 i
  positivity

variable (Q : Tube B hB stage w ω)
include Q

/-- The complete receiving writer is paid at onset, before any division
by positive receiving activity is licensed. -/
theorem strong_first_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hstage : stage ≠ 0) (R : StrongBox G t) (i j : Fin 6) (hi : i.val < 2) :
    (G).W t i j ≤ (7 / 1000) * t + 2 * innovationAllowance := by
  have ht4 : t ∈ Icc (0 : ℝ) 4000 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hf := strong_box_facts Q ht4 hstage R
  have hh := coordinate_upper_face (G) (.inl (i, j)) rfl le_rfl ht.1
    (u := 0) (b := innovationAllowance)
    (by
      change mindRelation ((G).state 0) i j ≤ 0
      rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
      unfold initialRelation
      split_ifs <;> norm_num)
    (fun s hs' ↦ Q.noise s ⟨hs'.1, hs'.2.trans (ht4.2.trans (by norm_num [horizon]))⟩ (.inl (i, j)))
    (fun _ ↦ 7 / 1000) intervalIntegrable_const (fun _ _ ↦ by norm_num) ?_
  · change (G).W t i j ≤ _ at hh
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, zero_add, mul_comm]
      using hh
  intro s hs' hface
  have hhor : s ∈ Icc (0 : ℝ) horizon :=
    ⟨hs'.1, hs'.2.trans (ht4.2.trans (by norm_num [horizon]))⟩
  have he := (strong_error_band Q ht4 hstage R hs' i hi).2
  have hr : 0 ≤ (G).r s j () ∧ (G).r s j () ≤ 45 / 100 :=
    ⟨(Q.caps s hhor j).2.1, (hf.2.1 s hs' j).2⟩
  have hx : 0 ≤ (G).x s i ∧ (G).x s i ≤ 45 / 100 :=
    ⟨(Q.caps s hhor i).1.1, (hf.2.1 s hs' i).1⟩
  have hw : 0 ≤ (G).W s i j := hface.le
  have hA : (1 / 100) * (G).r s j () * actualError G i s ≤ (1 / 100) * (45 / 100) * (10362 / 100)
      := by
    have hh := mul_le_mul_of_nonneg_left he hr.1
    nlinarith only [hh, hr.2]
  have hbinding : (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j) ≤ (99 / 100) * (45 / 100)
      ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left
      (show (G).r s j () - (G).W s i j ≤ 45 / 100 by linarith only [hr.2, hw]) hx.1
    nlinarith only [hh, hx.2]
  have hm := gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) s
  have hh := mul_le_mul_of_nonneg_left (add_le_add hA hbinding) hm.1
  rw [relation_drift]
  change (G).gain s * ((1 / 100) * (G).r s j () * actualError G i s +
    (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j)) ≤ 7 / 1000
  nlinarith only [hh, hm.2]

/-- The strong AB upper barrier is preserved after onset by F1's full
forcing interval, on the same continuing driver. -/
theorem strong_AB_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t) (i j : Fin 6)
    (hi : i.val < 2) (hj : j.val < 2) : (G).W t i j < 401 / 100 := by
  by_cases ht1 : t ≤ 1
  · have hh := strong_first_upper Q ⟨ht.1, ht1⟩ hstage R i j hi
    norm_num [innovationAllowance, deliveryAmplitude] at hh
    linarith only [hh, ht1]
  have h1t : 1 ≤ t := (lt_of_not_ge ht1).le
  have hfirst := strong_first_upper Q (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    hstage (R.restrict h1t) i j hi
  have hh := receiving_band (G) i j (a := 1) (t := t - 1)
    (b := 2 * innovationAllowance) (lo := 119 / 100) (hi := 170 / 100)
    (by norm_num) (by linarith only [h1t])
    (by
      rw [(physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.2]
      norm_num)
    (fun s _ ↦ (gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) s).1)
    (by
      intro s hs'
      have hs0 : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 1).trans hs'.1
      have hst : s ≤ t := by linarith only [hs'.2]
      have h1 := Q.noise s ⟨hs0, hst.trans (ht.2.trans (by norm_num [horizon]))⟩ (.inl (i, j))
      have h2 := Q.noise 1 (by norm_num [horizon]) (.inl (i, j))
      simp only [billedRow] at h1 h2
      exact (abs_sub _ _).trans (by linarith only [h1, h2]))
    (fun s hs' ↦ (strong_forcing_band Q ht hstage R ⟨hs'.1, by linarith only [hs'.2]⟩ i j hi hj).1)
    (fun s hs' ↦ (strong_forcing_band Q ht hstage R ⟨hs'.1, by linarith only [hs'.2]⟩ i j hi hj).2)
  let K := doseRetention (fun s ↦ ProjectedHistory.loss G i (1 + s)) (t - 1)
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hK1 : K ≤ 1 := doseRetention_le_one (by linarith only [h1t])
    (fun s _ ↦ fixed_loss_nonneg (1 + s) i)
  change _ ≤ (G).W (1 + (t - 1)) i j ∧
    (G).W (1 + (t - 1)) i j ≤ 170 / 100 + ((G).W 1 i j - 170 / 100) * K + 2 * (2 *
        innovationAllowance) at hh
  rw [show 1 + (t - 1) = t by ring] at hh
  norm_num [innovationAllowance, deliveryAmplitude] at hfirst hh
  nlinarith only [hh.2, hfirst, hK0, hK1]

end
end MindFormal.A617PaperConsumers.Formation

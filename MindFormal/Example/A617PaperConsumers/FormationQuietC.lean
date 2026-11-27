import MindFormal.Example.A617PaperConsumers.FormationQuietWriter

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

theorem quiet_C_drift {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : QuietBox G a t) {r : ℝ} (hr : r ∈ Icc a t) (j : Fin 6) :
    assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (2, j)) ≤
      (1 / 2500) * ((G).x r 0 + (G).x r 1) + deliveryAmplitude := by
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨ha.trans hr.1, hr.2.trans ht⟩
  have hout := box_outside Q ⟨ha.trans hat, ht⟩ R.global
  have hp := prediction_block ((G).W r 2) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout.2 r ⟨hrH.1, hr.2⟩ k hk).1)
    (fun k _ ↦ abs_le.mp (R.global.absW r ⟨hrH.1, hr.2⟩ 2 k))
    (fun k _ ↦ R.global.absW r ⟨hrH.1, hr.2⟩ 2 k)
  have hq := outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
    (ha.trans hat) R.global.quiet ⟨hrH.1, hr.2⟩ 2 (by norm_num)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg r 2)
    ((G).pulse_mem r 2) ((G).v r 2) (Q.values r hrH 2)
  rw [hq] at hd
  have hu := Q.outside_input r hrH 2 (by norm_num)
  have hE : actualError G 2 r ≤ (401 / 100) * ((G).x r 0 + (G).x r 1) +
      4 * (401 / 100) * (2 * innovationAllowance) + 3 * deliveryAmplitude := by
    rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω, hq]
    linarith only [hp.1, hd.2, hu, delivery_pos]
  have hS : 0 ≤ (G).x r 0 + (G).x r 1 :=
    add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
  have hpres := (Q.caps r hrH j).2
  have hx := (hout.2 r ⟨hrH.1, hr.2⟩ 2 (by norm_num)).1
  have hx0 := (Q.caps r hrH 2).1.1
  have hw := R.global.lower r ⟨hrH.1, hr.2⟩ 2 j
  have hA := mul_le_mul_of_nonneg_left hE hpres.1
  have hPS := mul_le_mul_of_nonneg_right hpres.2 hS
  have hsmall := mul_le_mul_of_nonneg_left
    (show (G).r r j () - (G).W r 2 j ≤ 901 / 1000 + 401 / 100 by
      linarith only [hpres.2, hw]) hx0
  have hbinding : (99 / 100) * (G).x r 2 * ((G).r r j () - (G).W r 2 j) ≤
      (99 / 100) * (2 * innovationAllowance) * (901 / 1000 + 401 / 100) := by
    nlinarith only [hsmall, hx]
  have hm := gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) r
  have hsum : (1 / 100) * (G).r r j () * actualError G 2 r +
      (99 / 100) * (G).x r 2 * ((G).r r j () - (G).W r 2 j) ≤
      (365 / 10000) * ((G).x r 0 + (G).x r 1) + deliveryAmplitude := by
    norm_num [innovationAllowance, deliveryAmplitude] at hA hbinding ⊢
    nlinarith only [hA, hbinding, hPS, hpres.2, hS]
  have hgS := mul_le_mul_of_nonneg_right hm.2 hS
  have hh := mul_le_mul_of_nonneg_left hsum hm.1
  rw [relation_drift]
  change (G).gain r * ((1 / 100) * (G).r r j () * actualError G 2 r +
    (99 / 100) * (G).x r 2 * ((G).r r j () - (G).W r 2 j)) ≤ _
  norm_num [deliveryAmplitude] at hh ⊢
  nlinarith only [hh, hgS, hm.2, hS]

/-- The receiving C row stays negative throughout quiet retention. Its
full receiving writer and action-returned sensory input are included. -/
theorem quiet_C_upper {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : QuietBox G a t)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    (hstart : (G).x a 0 + (G).x a 1 ≤ 8022 / 10000)
    (j : Fin 6) (hC : (G).W a 2 j ≤ -(133 / 100 : ℝ)) :
    (G).W t 2 j ≤ -(1329 / 1000 : ℝ) := by
  have hx0 : Continuous (fun s ↦ (G).x s 0) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hx1 : Continuous (fun s ↦ (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hh := coordinate_upper_face (G) (.inl (2, j)) rfl ha hat
    (u := -(133 / 100)) (b := innovationAllowance) hC
    (fun s hs ↦ Q.noise s ⟨ha.trans hs.1, hs.2.trans ht⟩ (.inl (2, j)))
    (fun s ↦ (1 / 2500) * ((G).x s 0 + (G).x s 1) + deliveryAmplitude)
    ((((hx0.add hx1).const_mul (1 / 2500)).add continuous_const).intervalIntegrable a t)
    (by
      intro s hs
      have h0 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 0).1.1
      have h1 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 1).1.1
      have he0 := delivery_pos.le
      positivity)
    (fun s hs _ ↦ quiet_C_drift Q ha hat ht R hs j)
  change (G).W t 2 j ≤ _ at hh
  have hi : IntervalIntegrable (fun s ↦ (1 / 2500) * ((G).x s 0 + (G).x s 1))
      volume a t := ((hx0.add hx1).const_mul (1 / 2500)).intervalIntegrable a t
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hh
  have hdose := quiet_prefix_dose Q ha hat ht R hu hstart
  have hlen : t - a ≤ horizon := by linarith only [ht, ha]
  have hmul := mul_le_mul_of_nonneg_left hlen delivery_pos.le
  norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hmul
  linarith only [hh, hdose, hmul]

end
end MindFormal.A617PaperConsumers.Formation

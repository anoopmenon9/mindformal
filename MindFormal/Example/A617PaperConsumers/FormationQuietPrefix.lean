import MindFormal.Example.A617PaperConsumers.FormationBox
import MindFormal.Example.A617PaperConsumers.FormationQuietAlgebra
import MindFormal.Run.A617PaperConsumers.FormationQuietKernel

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

structure QuietBox (P : PhysicalGlobalData 6 2 Unit Unit) (a t : ℝ) : Prop where
  global : StrongBox P t
  block : ∀ r ∈ Icc a t, ∀ i j : Fin 6, i.val < 2 → j.val < 2 →
    135 / 100 ≤ P.W r i j ∧ P.W r i j ≤ 145 / 100
  total : ∀ r ∈ Icc a t, P.x r 0 + P.x r 1 ≤ 803 / 1000

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

/-- The quiet comparison retains native A/B focus, all six predictors,
the D4 traces and all four outside loads. -/
theorem quiet_prefix_targets {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : QuietBox G a t)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    {r : ℝ} (hr : r ∈ Ioo a t) :
    (G).target 0 r + (G).target 1 r ≤ 97 / 100 * ((G).x r 0 + (G).x r 1) := by
  have hr0 : 0 ≤ r := ha.trans hr.1.le
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨hr0, hr.2.le.trans ht⟩
  have hout := box_outside Q ⟨ha.trans hat, ht⟩ R.global
  have hS0 : 0 ≤ (G).x r 0 + (G).x r 1 :=
    add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
  have hcap := R.total r ⟨hr.1.le, hr.2.le⟩
  have hp (i : Fin 6) (hi : i.val < 2) := prediction_block ((G).W r i) ((G).x r)
    (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout.2 r ⟨hr0, hr.2.le⟩ k hk).1)
    (fun k hk ↦ R.block r ⟨hr.1.le, hr.2.le⟩ i k hi hk)
    (fun k _ ↦ R.global.absW r ⟨hr0, hr.2.le⟩ i k)
  have hD (i : Fin 6) := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hrH i)
  have hq i : 0 ≤ (G).pulse r i ∧ (G).pulse r i ≤ 1 := by
    rcases (G).pulse_mem r i with he | he <;> (rw [he]; norm_num)
  have hload i (hi : i.val < 2) :
      135 / 100 * ((G).x r 0 + (G).x r 1) - 1 / 100000 ≤ (G).J r i ∧
      (G).J r i ≤ 145 / 100 * ((G).x r 0 + (G).x r 1) +
        (G).pulse r i / 100 + (G).r r i () / 1000 + 4 * (401 / 100) * (2 * innovationAllowance) +
        deliveryAmplitude / 40 := by
    have hpred := hp i hi
    have hdrive := hD i
    rw [hu r hr i hi] at hdrive
    have hrn := (Q.caps r hrH i).2.1
    rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω r i,
      hu r hr i hi]
    constructor
    · apply le_trans ?_ (le_max_left _ _)
      norm_num [innovationAllowance, deliveryAmplitude] at hpred
      nlinarith only [hpred.1, hdrive.1, (hq i).1, hrn]
    · apply max_le ?_ ?_
      · nlinarith only [hpred.2, hdrive.2]
      · have hb0 := allowance_pos.le
        have he0 := delivery_pos.le
        linarith only [hS0, (hq i).1, hrn, hb0, he0]
  have h0 := hload 0 (by norm_num)
  have h1 := hload 1 (by norm_num)
  have hr0 := (Q.caps r hrH 0).2.2
  have hr1 := (Q.caps r hrH 1).2.2
  have hqsum := actual_focus_pair_le (G) r (ha.trans hr.1.le) 0 1 (by norm_num)
  have hq0 := (hq 0).2
  have hq1 := (hq 1).2
  norm_num [innovationAllowance, deliveryAmplitude] at h0 h1
  have hu0 : (G).J r 0 ≤ 145 / 100 * ((G).x r 0 + (G).x r 1) + 12 / 1000 := by
    linarith only [h0.2, hr0, hq0]
  have hu1 : (G).J r 1 ≤ 145 / 100 * ((G).x r 0 + (G).x r 1) + 12 / 1000 := by
    linarith only [h1.2, hr1, hq1]
  have hus : (G).J r 0 + (G).J r 1 ≤ 290 / 100 * ((G).x r 0 + (G).x r 1) + 12 / 1000 := by
    linarith only [h0.2, h1.2, hr0, hr1, hqsum]
  change normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) 0 +
    normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) 1 ≤ _
  rw [(physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.1,
    (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.1]
  exact quiet_target_sum ((G).J r) (fun i ↦ (G).data.transform.nonneg _)
    ⟨hS0, hcap⟩ (by linarith only [h0.1]) (by linarith only [h1.1]) hu0 hu1 hus

/-- One dose bound covers the full ten-thousand-unit retention pause. -/
theorem quiet_prefix_dose {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : QuietBox G a t)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    (hstart : (G).x a 0 + (G).x a 1 ≤ 8022 / 10000) :
    (∫ s in a..t, (G).x s 0 + (G).x s 1) ≤ 268 / 1000 := by
  have hh := quiet_activity_dose (G) ha hat
    (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).1
    (fun s hs i ↦ Q.noise s ⟨hs.1, hs.2.trans ht⟩ (.inr (.inl i)))
    (fun s hs ↦ quiet_prefix_targets Q ha hat ht R hu hs)
  have hlen : t - a ≤ horizon := by linarith only [ht, ha]
  have hmul := mul_le_mul_of_nonneg_left hlen allowance_pos.le
  norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hmul
  linarith only [hh, hmul, hstart]

theorem quiet_prefix_decay {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : QuietBox G a t)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0) :
    (G).x t 0 + (G).x t 1 ≤ ((G).x a 0 + (G).x a 1 + 4 * innovationAllowance) *
      Real.exp (-3 * (t - a)) + (400 / 3) * innovationAllowance := by
  exact quiet_activity_decay (G) ha hat allowance_pos.le
    (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).1
    (fun s hs i ↦ Q.noise s ⟨hs.1, hs.2.trans ht⟩ (.inr (.inl i)))
    (fun s hs ↦ quiet_prefix_targets Q ha hat ht R hu hs)

end
end MindFormal.A617PaperConsumers.Formation

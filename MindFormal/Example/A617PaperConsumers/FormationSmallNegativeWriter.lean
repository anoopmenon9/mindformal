import MindFormal.Example.A617PaperConsumers.FormationSmallWriter

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem small_negative_writer_upper_algebra {m E x r W S : ℝ}
    (hm : 0 ≤ m ∧ m ≤ 101 / 10000) (hE : E ≤ 511 / 1000 + 401 / 100 * S)
    (hx : 0 ≤ x ∧ x ≤ S) (hr : 0 ≤ r ∧ r ≤ 901 / 1000) (hW : -(4 : ℝ) ≤ W) :
    m * ((1 / 100) * r * E + (99 / 100) * x * (r - W)) ≤
      (5 / 100) * S + (2 / 10000) * r := by
  have hS := hx.1.trans hx.2
  have hA := mul_le_mul_of_nonneg_left hE hr.1
  have hSr := mul_le_mul_of_nonneg_right hr.2 hS
  have hB := mul_le_mul_of_nonneg_left
    (show r - W ≤ 4901 / 1000 by linarith only [hr.2, hW]) hx.1
  have hsum : (1 / 100) * r * E + (99 / 100) * x * (r - W) ≤
      (493 / 100) * S + (6 / 1000) * r := by
    nlinarith only [hA, hSr, hB, hx.2, hr.1, hS]
  have hh := mul_le_mul_of_nonneg_left hsum hm.1
  have hupper : 0 ≤ (493 / 100) * S + (6 / 1000) * r :=
    add_nonneg (mul_nonneg (by norm_num) hS) (mul_nonneg (by norm_num) hr.1)
  have hp := mul_le_mul_of_nonneg_right hm.2 hupper
  nlinarith only [hh, hp, hS, hr.1]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem small_negative_upper_drift {a t c r : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (R : SmallBox G a t c) (hr : r ∈ Icc a t) (i j : Fin 6)
    (hi : i.val < 2) (_hj : j.val < 2) (hu : (G).input r i ≤ 1 / 2)
    (hW : -(4 : ℝ) ≤ (G).W r i j) :
    assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (i, j)) ≤
      (5 / 100) * ((G).x r 0 + (G).x r 1) + (2 / 10000) * (G).r r j () := by
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨ha.trans hr.1, hr.2.trans ht⟩
  have hE := (small_loads Q ha hat ht R hr i hi).2.2
  have hx0 := (Q.caps r hrH 0).1.1
  have hx1 := (Q.caps r hrH 1).1.1
  have hxi : (G).x r i ≤ (G).x r 0 + (G).x r 1 := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl <;> linarith only [hx0, hx1]
  rw [relation_drift]
  change (G).gain r * ((1 / 100) * (G).r r j () * actualError G i r +
    (99 / 100) * (G).x r i * ((G).r r j () - (G).W r i j)) ≤ _
  exact small_negative_writer_upper_algebra (gain_cap r) (by linarith only [hE, hu])
    ⟨(Q.caps r hrH i).1.1, hxi⟩ (Q.caps r hrH j).2 hW

theorem small_negative_AB_upper_budget {a t c u : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : SmallBox G a t c) (i j : Fin 6)
    (hi : i.val < 2) (hj : j.val < 2) (hu0 : -(4 : ℝ) ≤ u) (hstart : (G).W a i j ≤ u)
    (hu : ∀ r ∈ Icc a t, (G).input r i ≤ 1 / 2) :
    (G).W t i j ≤ u + (502 / 10000) * (∫ s in a..t, (G).x s 0 + (G).x s 1) +
      (2 / 100000) * (G).r a j () + 2 * innovationAllowance := by
  have hSc : Continuous (fun s ↦ (G).x s 0 + (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hrc : Continuous (fun s ↦ (G).r s j ()) := by
    unfold PhysicalGlobalData.r mindTrace
    fun_prop
  have hiS : IntervalIntegrable (fun s ↦ (5 / 100) * ((G).x s 0 + (G).x s 1)) volume a t :=
    (hSc.const_mul (5 / 100)).intervalIntegrable a t
  have hir : IntervalIntegrable (fun s ↦ (2 / 10000) * (G).r s j ()) volume a t :=
    (hrc.const_mul (2 / 10000)).intervalIntegrable a t
  have hh := coordinate_upper_face G (.inl (i, j)) rfl ha hat hstart
    (fun s hs ↦ Q.noise s ⟨ha.trans hs.1, hs.2.trans ht⟩ (.inl (i, j)))
    (fun s ↦ (5 / 100) * ((G).x s 0 + (G).x s 1) + (2 / 10000) * (G).r s j ())
    (hiS.add hir) (by
      intro s hs
      have h0 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 0).1.1
      have h1 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 1).1.1
      have hr := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ j).2.1
      positivity)
    (fun s hs hf ↦ small_negative_upper_drift Q ha hat ht R hs i j hi hj
      (hu s hs) (hu0.trans hf.le))
  change (G).W t i j ≤ _ at hh
  rw [intervalIntegral.integral_add hiS hir,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hh
  have htrace := trace_activity_dose G j ha hat
    (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.1
  have hjS : (∫ s in a..t, (G).x s j) ≤ ∫ s in a..t, (G).x s 0 + (G).x s 1 := by
    apply intervalIntegral.integral_mono_on (μ := volume) hat
      ((by unfold PhysicalGlobalData.x mindActivity; fun_prop :
        Continuous fun s ↦ (G).x s j).intervalIntegrable a t) (hSc.intervalIntegrable a t)
    intro s hs
    have h0 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 0).1.1
    have h1 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 1).1.1
    change (G).x s j ≤ (G).x s 0 + (G).x s 1
    have he : j = 0 ∨ j = 1 := by omega
    rcases he with rfl | rfl <;> linarith only [h0, h1]
  linarith only [hh, htrace, hjS]


end
end MindFormal.A617PaperConsumers.Formation

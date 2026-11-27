import MindFormal.Example.A617PaperConsumers.FormationSmallDose

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem small_writer_upper_algebra {m E x r W S : ℝ}
    (hm : 0 ≤ m ∧ m ≤ 101 / 10000) (hE : E ≤ 511 / 1000 + 401 / 100 * S)
    (hx : 0 ≤ x ∧ x ≤ S) (hr : 0 ≤ r ∧ r ≤ 901 / 1000) (hW : 0 ≤ W) :
    m * ((1 / 100) * r * E + (99 / 100) * x * (r - W)) ≤
      (1 / 100) * S + (2 / 10000) * r := by
  have hS := hx.1.trans hx.2
  have hA := mul_le_mul_of_nonneg_left hE hr.1
  have hSr := mul_le_mul_of_nonneg_right hr.2 hS
  have hB := mul_le_mul_of_nonneg_left
    (show r - W ≤ 901 / 1000 by linarith only [hr.2, hW]) hx.1
  have hsum : (1 / 100) * r * E + (99 / 100) * x * (r - W) ≤
      (93 / 100) * S + (6 / 1000) * r := by
    nlinarith only [hA, hSr, hB, hx.2, hr.1, hS]
  have hh := mul_le_mul_of_nonneg_left hsum hm.1
  have hupper : 0 ≤ (93 / 100) * S + (6 / 1000) * r :=
    add_nonneg (mul_nonneg (by norm_num) hS) (mul_nonneg (by norm_num) hr.1)
  have hp := mul_le_mul_of_nonneg_right hm.2 hupper
  nlinarith only [hh, hp, hS, hr.1]

theorem small_writer_lower_algebra {m E x r W S : ℝ}
    (hm : 0 ≤ m ∧ m ≤ 101 / 10000) (hE : -(34 / 100) * S - 1 / 100000 ≤ E)
    (hx : 0 ≤ x) (hS : 0 ≤ S) (hr : 0 ≤ r ∧ r ≤ 901 / 1000) (hW : W ≤ 0) :
    -((4 / 100000) * S + 1 / 10 ^ 8) ≤
      m * ((1 / 100) * r * E + (99 / 100) * x * (r - W)) := by
  have hA := mul_le_mul_of_nonneg_left hE hr.1
  have hSr := mul_le_mul_of_nonneg_right hr.2 hS
  have hB : 0 ≤ (99 / 100) * x * (r - W) := by
    apply mul_nonneg (mul_nonneg (by norm_num) hx)
    linarith only [hr.1, hW]
  have hsum : -((31 / 10000) * S + 1 / 10000000) ≤
      (1 / 100) * r * E + (99 / 100) * x * (r - W) := by
    nlinarith only [hA, hSr, hr.2, hB, hS]
  have hh := mul_le_mul_of_nonneg_left hsum hm.1
  have hp := mul_le_mul_of_nonneg_right hm.2
    (show 0 ≤ (31 / 10000) * S + 1 / 10000000 by positivity)
  nlinarith only [hh, hp, hS]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem small_upper_drift {a t c r : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (R : SmallBox G a t c) (hr : r ∈ Icc a t) (i j : Fin 6)
    (hi : i.val < 2) (_hj : j.val < 2) (hu : (G).input r i ≤ 1 / 2)
    (hW : 0 ≤ (G).W r i j) :
    assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (i, j)) ≤
      (1 / 100) * ((G).x r 0 + (G).x r 1) + (2 / 10000) * (G).r r j () := by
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
  exact small_writer_upper_algebra (gain_cap r) (by linarith only [hE, hu])
    ⟨(Q.caps r hrH i).1.1, hxi⟩ (Q.caps r hrH j).2 hW

theorem small_lower_drift {a t c r : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (R : SmallBox G a t c) (hr : r ∈ Icc a t) (i j : Fin 6)
    (hi : i.val < 2) (_hj : j.val < 2) (hW : (G).W r i j ≤ 0) :
    -((4 / 100000) * ((G).x r 0 + (G).x r 1) + 1 / 10 ^ 8) ≤
      assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (i, j)) := by
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨ha.trans hr.1, hr.2.trans ht⟩
  rw [relation_drift]
  change _ ≤ (G).gain r * ((1 / 100) * (G).r r j () * actualError G i r +
    (99 / 100) * (G).x r i * ((G).r r j () - (G).W r i j))
  exact small_writer_lower_algebra (gain_cap r) (small_loads Q ha hat ht R hr i hi).2.1
    (Q.caps r hrH i).1.1
    (add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1) (Q.caps r hrH j).2 hW

theorem small_AB_upper_budget {a t c u : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : SmallBox G a t c) (i j : Fin 6)
    (hi : i.val < 2) (hj : j.val < 2) (hu0 : 0 ≤ u) (hstart : (G).W a i j ≤ u)
    (hu : ∀ r ∈ Icc a t, (G).input r i ≤ 1 / 2) :
    (G).W t i j ≤ u + (102 / 10000) * (∫ s in a..t, (G).x s 0 + (G).x s 1) +
      (2 / 100000) * (G).r a j () + 2 * innovationAllowance := by
  have hSc : Continuous (fun s ↦ (G).x s 0 + (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hrc : Continuous (fun s ↦ (G).r s j ()) := by
    unfold PhysicalGlobalData.r mindTrace
    fun_prop
  have hiS : IntervalIntegrable (fun s ↦ (1 / 100) * ((G).x s 0 + (G).x s 1)) volume a t :=
    (hSc.const_mul (1 / 100)).intervalIntegrable a t
  have hir : IntervalIntegrable (fun s ↦ (2 / 10000) * (G).r s j ()) volume a t :=
    (hrc.const_mul (2 / 10000)).intervalIntegrable a t
  have hh := coordinate_upper_face G (.inl (i, j)) rfl ha hat hstart
    (fun s hs ↦ Q.noise s ⟨ha.trans hs.1, hs.2.trans ht⟩ (.inl (i, j)))
    (fun s ↦ (1 / 100) * ((G).x s 0 + (G).x s 1) + (2 / 10000) * (G).r s j ())
    (hiS.add hir) (by
      intro s hs
      have h0 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 0).1.1
      have h1 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 1).1.1
      have hr := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ j).2.1
      positivity)
    (fun s hs hf ↦ small_upper_drift Q ha hat ht R hs i j hi hj (hu s hs) (hu0.trans hf.le))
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

theorem small_AB_lower_budget {a t c u : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : SmallBox G a t c) (i j : Fin 6)
    (hi : i.val < 2) (hj : j.val < 2) (hu0 : u ≤ 0) (hstart : u ≤ (G).W a i j) :
    u - (4 / 100000) * (∫ s in a..t, (G).x s 0 + (G).x s 1) -
      (t - a) / 10 ^ 8 - 2 * innovationAllowance ≤ (G).W t i j := by
  have hSc : Continuous (fun s ↦ (G).x s 0 + (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hiS : IntervalIntegrable (fun s ↦ (4 / 100000) * ((G).x s 0 + (G).x s 1)) volume a t :=
    (hSc.const_mul (4 / 100000)).intervalIntegrable a t
  have hh := coordinate_lower_face G (.inl (i, j)) rfl ha hat hstart
    (fun s hs ↦ Q.noise s ⟨ha.trans hs.1, hs.2.trans ht⟩ (.inl (i, j)))
    (fun s ↦ (4 / 100000) * ((G).x s 0 + (G).x s 1) + 1 / 10 ^ 8)
    (hiS.add intervalIntegrable_const) (by
      intro s hs
      have h0 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 0).1.1
      have h1 := (Q.caps s ⟨ha.trans hs.1, hs.2.trans ht⟩ 1).1.1
      positivity)
    (fun s hs hf ↦ small_lower_drift Q ha hat ht R hs i j hi hj (hf.le.trans hu0))
  change _ ≤ (G).W t i j at hh
  rw [intervalIntegral.integral_add hiS intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hh
  linarith only [hh]

end
end MindFormal.A617PaperConsumers.Formation

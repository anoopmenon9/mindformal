import MindFormal.Example.A617PaperConsumers.FormationQuietPrefix
import MindFormal.Run.A617PaperConsumers.FormationTraceDose

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem quiet_writer_abs {m E x r W S : ℝ}
    (hm : 0 ≤ m ∧ m ≤ 101 / 10000) (hE : |E| ≤ 101 / 10000 + 145 / 100 * S)
    (hx : 0 ≤ x ∧ x ≤ S) (hr : 0 ≤ r ∧ r ≤ 901 / 1000)
    (hW : |W| ≤ 145 / 100) :
    |m * ((1 / 100) * r * E + (99 / 100) * x * (r - W))| ≤ (24 / 1000) * S + (2 / 10 ^ 6) * r := by
  have hS : 0 ≤ S := hx.1.trans hx.2
  have hA : |(1 / 100 : ℝ) * r * E| ≤ (1 / 100) * r * (101 / 10000 + 145 / 100 * S) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    exact mul_le_mul_of_nonneg_left hE (mul_nonneg (by norm_num) hr.1)
  have hrW : |r - W| ≤ 901 / 1000 + 145 / 100 :=
    (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hr.1]; exact hr.2) hW)
  have hB : |(99 / 100 : ℝ) * x * (r - W)| ≤ (99 / 100) * S * (901 / 1000 + 145 / 100) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by norm_num)) hrW
      (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_of_nonneg hm.1]
  have hh := (abs_add_le _ _).trans (add_le_add hA hB)
  have htop := mul_le_mul hm.2 hh (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 101 / 10000)
  have hSr := mul_le_mul_of_nonneg_right hr.2 hS
  nlinarith only [htop, hSr, hr.1, hS]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem quiet_prefix_writer {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : QuietBox G a t)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    {r : ℝ} (hr : r ∈ Ioo a t) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    |assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (i, j))| ≤
      (24 / 1000) * ((G).x r 0 + (G).x r 1) + (2 / 10 ^ 6) * (G).r r j () := by
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨ha.trans hr.1.le, hr.2.le.trans ht⟩
  have hout := box_outside Q ⟨ha.trans hat, ht⟩ R.global
  have hp := prediction_block ((G).W r i) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout.2 r ⟨hrH.1, hr.2.le⟩ k hk).1)
    (fun k hk ↦ R.block r ⟨hr.1.le, hr.2.le⟩ i k hi hk)
    (fun k _ ↦ R.global.absW r ⟨hrH.1, hr.2.le⟩ i k)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hrH i)
  rw [hu r hr i hi] at hd
  have hq : 0 ≤ (G).pulse r i ∧ (G).pulse r i ≤ 1 := by
    rcases (G).pulse_mem r i with he | he <;> (rw [he]; norm_num)
  have hS : 0 ≤ (G).x r 0 + (G).x r 1 :=
    add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
  have hE : |actualError G i r| ≤ 101 / 10000 + 145 / 100 * ((G).x r 0 + (G).x r 1) := by
    rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω,
      hu r hr i hi]
    apply abs_le.mpr
    norm_num [innovationAllowance, deliveryAmplitude] at hp hd
    constructor <;> linarith only [hp.1, hp.2, hd.1, hd.2, hq.1, hq.2, hS]
  have hxi : (G).x r i ≤ (G).x r 0 + (G).x r 1 := by
    have hii : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
    rcases hii with rfl | rfl <;> linarith only [(Q.caps r hrH 0).1.1, (Q.caps r hrH 1).1.1]
  have hw := R.block r ⟨hr.1.le, hr.2.le⟩ i j hi hj
  rw [relation_drift]
  change |(G).gain r * ((1 / 100) * (G).r r j () * actualError G i r +
    (99 / 100) * (G).x r i * ((G).r r j () - (G).W r i j))| ≤ _
  exact quiet_writer_abs (gain_cap r) hE ⟨(Q.caps r hrH i).1.1, hxi⟩
    (Q.caps r hrH j).2 (abs_le.mpr ⟨by linarith only [hw.1], hw.2⟩)

/-- The complete signed relation increment during the blank phase is
small, even over the entire long retention time. -/
theorem quiet_relation_variation {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ horizon) (R : QuietBox G a t)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    (hstart : (G).x a 0 + (G).x a 1 ≤ 8022 / 10000)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    |(G).W t i j - (G).W a i j| < 65 / 10000 := by
  have hS := quiet_prefix_dose Q ha hat ht R hu hstart
  have hx0 : Continuous (fun s ↦ (G).x s 0) := by unfold PhysicalGlobalData.x mindActivity; fun_prop
  have hx1 : Continuous (fun s ↦ (G).x s 1) := by unfold PhysicalGlobalData.x mindActivity; fun_prop
  have hxj : Continuous (fun s ↦ (G).x s j) := by unfold PhysicalGlobalData.x mindActivity; fun_prop
  have hrj : Continuous (fun s ↦ (G).r s j ()) := by unfold PhysicalGlobalData.r mindTrace; fun_prop
  have hjS : (∫ s in a..t, (G).x s j) ≤ ∫ s in a..t, (G).x s 0 + (G).x s 1 := by
    apply intervalIntegral.integral_mono_on (μ := volume) hat (hxj.intervalIntegrable a t)
      ((hx0.add hx1).intervalIntegrable a t)
    intro s hs
    change (G).x s j ≤ (G).x s 0 + (G).x s 1
    have hsH : s ∈ Icc (0 : ℝ) horizon := ⟨ha.trans hs.1, hs.2.trans ht⟩
    have he : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
    rcases he with rfl | rfl <;> linarith only [(Q.caps s hsH 0).1.1, (Q.caps s hsH 1).1.1]
  have htrace := trace_activity_dose (G) j ha hat
    (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.1
  have hentry := (Q.caps a ⟨ha, hat.trans ht⟩ j).2.2
  let f := fun s ↦ assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j))
  have hfi : IntervalIntegrable f volume a t :=
    physicalGlobal_drift_coordinate_integrable (G) _ ha hat
  have hBs : IntervalIntegrable (fun s ↦ (24 / 1000) * ((G).x s 0 + (G).x s 1)) volume a t :=
    ((hx0.add hx1).const_mul (24 / 1000)).intervalIntegrable a t
  have hBr : IntervalIntegrable (fun s ↦ (2 / 10 ^ 6) * (G).r s j ()) volume a t :=
    (hrj.const_mul (2 / 10 ^ 6)).intervalIntegrable a t
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hat hfi.abs
    (hBs.add hBr)
    (fun s hs ↦ quiet_prefix_writer Q ha hat ht R hu hs i j hi hj)
  rw [intervalIntegral.integral_add hBs hBr,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have he := physicalGlobal_increment (G) (.inl (i, j)) rfl ha hat
  change (G).W t i j - (G).W a i j = (∫ s in a..t, f s) +
    ((G).driver t.toNNReal (.inl (i, j)) - (G).driver a.toNNReal (.inl (i, j))) at he
  have hn1 := Q.noise t ⟨ha.trans hat, ht⟩ (.inl (i, j))
  have hn2 := Q.noise a ⟨ha, hat.trans ht⟩ (.inl (i, j))
  simp only [billedRow] at hn1 hn2
  have hn : |(G).driver t.toNNReal (.inl (i, j)) - (G).driver a.toNNReal (.inl (i, j))| ≤
      2 * innovationAllowance := (abs_sub _ _).trans (by linarith only [hn1, hn2])
  rw [he]
  have hI := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hat (f := f)
  have hh := (abs_add_le _ _).trans (add_le_add (hI.trans hmono) hn)
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh, htrace, hentry, hjS, hS]

end
end MindFormal.A617PaperConsumers.Formation

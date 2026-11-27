import MindFormal.Example.A617PaperConsumers.FormationSmallPreparation

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω}

theorem weak_endpoint_nonnegative (Q : Tube B hB 2 w ω) (i j : Fin 6)
    (hi : i.val < 2) (hj : j.val < 2) :
    -(4 * innovationAllowance) ≤ (fixedPath B hB 2 w ω).W 14000 i j := by
  let P := fixedPath B hB 2 w ω
  have R := weak_preparation_box Q (show (14000 : ℝ) ∈ Icc (5000 : ℝ) 14000 by norm_num)
  have hstart := weak_relation_onset Q (show (5001 : ℝ) ∈ Icc (5000 : ℝ) 5001 by norm_num)
    (R.restrict (by norm_num)) i j hi hj
  have hh := phase_receiving_band Q i j (by norm_num : (0 : ℝ) ≤ 5001)
    (by norm_num : (5001 : ℝ) ≤ 14000) (by norm_num [horizon])
    (fun s hs ↦ weak_forcing_band Q (by norm_num) R hs i j hi hj)
  have hr := phase_retention_bounds (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω)
    i (by norm_num : (5001 : ℝ) ≤ 14000)
  have hp := mul_nonneg (show 0 ≤ P.W 5001 i j by linarith only [hstart.1]) hr.1
  have hlow := hh.1
  simp only [zero_add, sub_zero] at hlow
  change P.W 5001 i j * phaseRetention P i 5001 14000 -
    4 * innovationAllowance ≤ P.W 14000 i j at hlow
  linarith only [hlow, hp]

theorem small_query_diagonal {stage : Fin 3} (Q : Tube B hB stage w ω) (hs : stage ≠ 1)
    {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ)) (i : Fin 6) (hi : i.val < 2) :
    -(1 / 1000 : ℝ) < (fixedPath B hB stage w ω).W t i i := by
  have hstart : -(4 * innovationAllowance) ≤
      (fixedPath B hB stage w ω).W (smallStart stage) i i := by
    by_cases h0 : stage = 0
    · subst stage
      rw [show smallStart 0 = (0 : ℝ) by simp [smallStart]]
      dsimp only [PhysicalGlobalData.W]
      rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω]
      have he : i = 0 ∨ i = 1 := by omega
      rcases he with rfl | rfl <;>
        norm_num [initialRelation, innovationAllowance, deliveryAmplitude]
    · have h2 : stage = 2 := by omega
      subst stage
      rw [show smallStart 2 = (14000 : ℝ) by simp [smallStart]]
      exact weak_endpoint_nonnegative Q i i hi hi
  have hh := small_late_lower Q hs ht i i hi hi
    (neg_nonpos.mpr (mul_nonneg (by norm_num) allowance_pos.le)) hstart
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh]

end
end MindFormal.A617PaperConsumers.Formation

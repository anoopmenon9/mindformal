import MindFormal.Example.A617PaperConsumers.FormationWeakEnd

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

/-- The full native weak preparation reaches the source's terminal
relation interval with all original innovations and both II writers. -/
theorem weak_endpoint_refined (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    -(1 / 1000 : ℝ) < (G).W 14000 i j ∧ (G).W 14000 i j < 3291 / 10000 := by
  have hstart := weak_middle_relations Q
    (show (10502 : ℝ) ∈ Icc (10500 : ℝ) 14000 by norm_num) i j hi hj
  have hh := phase_receiving_band Q i j (by norm_num : (0 : ℝ) ≤ 10502)
    (by norm_num : (10502 : ℝ) ≤ 14000) (by norm_num [horizon])
    (fun s hs ↦ weak_terminal_forcing Q hs i j hi hj)
  have hr := phase_retention_bounds (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω)
    i (by norm_num : (10502 : ℝ) ≤ 14000)
  have he := phase_retention_exp (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω)
    i (by norm_num : (0 : ℝ) ≤ 10502) (by norm_num : (10502 : ℝ) ≤ 14000)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (fun s hs ↦ (weak_late_filters Q hs i hi).1.1)
  have hsmall : phaseRetention G i 10502 14000 ≤ 1 / 20 :=
    he.trans ((Real.exp_le_exp.mpr (by norm_num)).trans exp_neg_three.le)
  have hp := mul_le_mul_of_nonneg_right
    (show (G).W 10502 i j - 32 / 100 ≤ 1 / 2 - 32 / 100 by linarith only [hstart.2]) hr.1
  have hp' := mul_le_mul_of_nonneg_left hsmall
    (by norm_num : (0 : ℝ) ≤ 1 / 2 - 32 / 100)
  have hl := (weak_AB_improved Q (show (14000 : ℝ) ∈ Icc (5000 : ℝ) 14000 by norm_num)
    (weak_preparation_box Q (by norm_num)) i j hi hj).1
  refine ⟨hl, ?_⟩
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh.2, hp, hp']


end
end MindFormal.A617PaperConsumers.Formation

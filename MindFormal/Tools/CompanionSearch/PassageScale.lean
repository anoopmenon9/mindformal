/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A739PassageEvaluation.Transform
import MindFormal.Tools.A699Shared.OUMean

/-! Exact reflected constant-target passage laws and the printed mean integral. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open A699Shared A739PassageEvaluation A735HeldSurvival
open scoped NNReal ENNReal

theorem mean_double_integral (ν χ T α x : ℝ) :
    ouMeanPotential ν χ T α x = (2 / χ ^ 2) * ∫ y in x..α,
      ∫ z in (0 : ℝ)..y,
        Real.exp (ν / χ ^ 2 * (y ^ 2 - z ^ 2 - 2 * T * (y - z))) := by
  unfold ouMeanPotential
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  unfold ouKernel ouScale ouMass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The evaluated R6 transform and R7 mean for the explicitly constructed reflected comparison. The
entire function is the coefficient series `passageU`; no chance or mean is supplied. -/
def ScalarPassageLaw (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0)
    (T χ α x : ℝ) : Prop :=
    (μ {ω | startHit ν T x χ B hc α ω = ⊤} = 0) ∧
    (∀ q : ℝ, 0 < q →
      (∫ ω, Real.exp (-q * startTime ν T x χ B hc α ω) ∂μ) =
        passageU ν T χ q x / passageU ν T χ q α) ∧
    (∀ q : ℝ, 0 < q →
      (∫ t in Ioi (0 : ℝ), Real.exp (-q * t) *
        (1 - sourcePassage hB t.toNNReal ν (fun _ ↦ T)
          (intervalIntegrable_const) x χ α)) =
        (1 - passageU ν T χ q x / passageU ν T χ q α) / q) ∧
    ((∫⁻ ω, levelHit (startGlobal ν T x χ B hc) α ω ∂μ) =
      ENNReal.ofReal (ouMeanPotential ν χ T α x)) ∧
    Integrable (fun ω ↦ ENNReal.toReal (levelHit (startGlobal ν T x χ B hc) α ω)) μ ∧
    (∫ ω, ENNReal.toReal (levelHit (startGlobal ν T x χ B hc) α ω) ∂μ) =
      (2 / χ ^ 2) * ∫ y in x..α, ∫ z in (0 : ℝ)..y,
        Real.exp ((ν : ℝ) / χ ^ 2 * (y ^ 2 - z ^ 2 - 2 * T * (y - z)))

theorem scalar_passage_scale (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0)
    (T χ α x : ℝ) (hχ : 0 < χ) (hx : 0 ≤ x) (hxα : x < α) :
    ScalarPassageLaw hB hc ν T χ α x := by
  unfold ScalarPassageLaw
  have hl := start_passage_law hB hc ν T hx hxα.le hχ.ne' (hx.trans_lt hxα)
  have hm := global_ou_mean hB hc ν χ T α x hχ.ne' hx hxα.le
  refine ⟨hl.1, hl.2, ?_, hm.1, hm.2.2.1, ?_⟩
  · intro q hq
    exact source_transform hB ν T hx hxα hχ hq
  · exact hm.2.2.2.trans (mean_double_integral ν χ T α x)

end
end MindFormal.CompanionSearch

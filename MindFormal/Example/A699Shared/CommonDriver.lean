import MindFormal.Example.A699Shared.CommonConstruction
import MindFormal.Run.ActualScalarPaths
import MindFormal.Run.ReflectedOU.OriginalSource
import MindFormal.Tools.ReflectedOU.Consequences
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The global builder's common continuous version of the original activity
source, including its F0-measurable null-set extension. -/
def brownian (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (global P G hG ω).driver t (.inr (.inl 0))/P.G

theorem brownian_continuous (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    Continuous (fun t ↦ brownian P G hG t ω) :=
  ((continuous_apply _).comp (global P G hG ω).driver.continuous).div_const _

theorem brownian_measurable (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (t : ℝ≥0) : Measurable (brownian P G hG t) := by
  have hm := (ContinuousMap.measurable_eval (Y := ℝ)
    (⟨t,t.coe_nonneg,le_rfl⟩ : HorizonTime (t:ℝ))).comp
      (actualScalarDriver_measurable (data P G hG).toPhysicalNoiseData t 0)
  exact hm.div_const P.G

theorem brownian_zero (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) : brownian P G hG 0 ω = 0 := by
  unfold brownian
  rw [(global P G hG ω).driver_zero]
  simp

theorem ae_brownian_original (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t, brownian P G hG t ω = G.brownian (.inr (.inl 0)) t ω := by
  filter_upwards [ae_fields P G hG] with ω hω t
  unfold brownian
  rw [hω.1,loading_formula]
  change P.G*G.brownian (.inr (.inl 0)) t ω/P.G = _
  exact mul_div_cancel_left₀ _ (ne_of_gt P.G_pos)

/-- The common source retains the original Brownian law, not merely its moments. -/
theorem brownian_law (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : IsBrownianReal (brownian P G hG) G.μ := by
  refine ⟨(G.isBrownian (.inr (.inl 0))).toIsPreBrownianReal.congr (fun t ↦ ?_),
    ae_of_all _ (brownian_continuous P G hG)⟩
  filter_upwards [ae_brownian_original P G hG] with ω hω
  exact (hω t).symm

end
end MindFormal.A699Shared.CommonNoise

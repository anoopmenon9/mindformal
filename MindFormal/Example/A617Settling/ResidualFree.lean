import MindFormal.Example.A617Settling.ResidualChange
import MindFormal.Run.A617Settling.FreeCoordinates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! On each analytic localization, the equivalent Brownian paths remove
the complete non-trace drift. These identities concern the original run. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem drift_removed (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) (n : ℕ) (ω : Ω)
    (W : (A × UnconfinedLearning.Coord) → C(Icc (0 : ℝ≥0) H, ℝ))
    (hW : ∀ j t, W j t = G.brownian j t ω -
      ∫ r in Ioc 0 (t : ℝ≥0),
        clampBox (n : ℝ≥0) (noiseDrift ε hε G complete s r ω) j ∂timeMeasure)
    (hb : ∀ t ≤ H, ‖noiseDrift ε hε G complete s t ω‖ ≤ n)
    (a : A) (j : UnconfinedLearning.Coord) (hj : j ≠ .inr (.inr (.inr (0, ()))))
    (hd : ∀ t, (native ε hε G complete s a ω).driver t j = ε * G.brownian (a, j) t ω)
    (t : Icc (0 : ℝ≥0) H) :
    (∫ r in (0 : ℝ)..(t : ℝ),
      assembledDrift (native ε hε G complete s a ω).data
        ((native ε hε G complete s a ω).input r)
        ((native ε hε G complete s a ω).pulse r)
        ((native ε hε G complete s a ω).state r) j) +
      (native ε hε G complete s a ω).driver t j = ε * W (a,j) t := by
  let b := fun r : ℝ ↦ assembledDrift (coefficients ε)
    ((native ε hε G complete s a ω).input r)
    ((native ε hε G complete s a ω).pulse r)
    ((native ε hε G complete s a ω).state r) j
  have hi : (∫ r in Ioc 0 (t : ℝ≥0),
      clampBox (n : ℝ≥0) (noiseDrift ε hε G complete s r ω) (a,j) ∂timeMeasure) =
        -(∫ r in (0 : ℝ)..(t : ℝ), b r) / ε := by
    rw [setIntegral_Ioc_timeMeasure]
    calc
      _ = ∫ r in (0 : ℝ)..(t : ℝ), -b r / ε := by
        apply intervalIntegral.integral_congr
        intro r hr
        dsimp only
        rw [uIcc_of_le (t : ℝ≥0).coe_nonneg] at hr
        have hrH : r.toNNReal ≤ H := by
          calc
            r.toNNReal ≤ (t : ℝ≥0) := by
              simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
            _ ≤ H := t.property.2
        rw [clampBox_of_mem (mem_closedBall_zero_iff.mpr (hb r.toNNReal hrH))]
        simp only [noiseDrift, ite_eq_right hj, nativeDrift,
          Real.coe_toNNReal r hr.1, b]
      _ = _ := by rw [intervalIntegral.integral_div, intervalIntegral.integral_neg]
  change (∫ r in (0 : ℝ)..(t : ℝ), b r) + _ = _
  rw [hd, hW, hi]
  field_simp [ne_of_gt hε]
  ring

end
end MindFormal.A617Settling.Residual

import MindFormal.Run.A630NativeMargins.MeanIntegral
import MindFormal.Run.A630NativeMargins.TransformedFloor
import MindFormal.Run.A678NativeEncounter.Sharp

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair CountableContinuationRepair A674GeneralNoise
open scoped NNReal Topology BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
/-- The sharp path's minimal regulator is literally the supplied
complete run's physical activity push, as determined by its original
innovation and full native integral equation. -/
theorem sharp_push_identification (a : A) (ω : Ω)
    (P : SharpPath (N a) (n a) (V a) (Λ a))
    (hd : P.data = (E.observed.member a).drift)
    (hx : ∀ t, P.state t = E.observed.path a t.toNNReal ω)
    (hu : ∀ t, P.input t = E.observed.input t.toNNReal ω a)
    (hq : ∀ t, P.pulse t = E.observed.rawMode t.toNNReal ω a)
    (hw : ∀ t c, P.driver t c = CompleteProjection.coordinateInnovation E a c t ω)
    (i : Fin (N a)) (t : ℝ) (ht : 0 ≤ t) :
    P.realPush t i = nativePush E a i t.toNNReal ω := by
  have he := P.activity_increment i (a := 0) (b := t) le_rfl ht
  rw [Real.toNNReal_zero, P.driver_zero, Pi.zero_apply, (P.reflection_field i).1,
    sub_zero, sub_zero, hw, hx, hx] at he
  have hi : (∫ s in (0 : ℝ)..t, P.data.activity.ν *
      (P.target i s - mindActivity (P.state s) i)) =
      ∫ s in Ioc 0 t.toNNReal, CompleteProjection.writer E a s ω (.inr (.inl i))
        ∂timeMeasure := by
    rw [integral_time_eq, Real.coe_toNNReal _ ht]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    unfold SharpPath.target
    rw [hd, hu, hq, hx]
    rfl
  rw [hi] at he
  simp only [CompleteProjection.coordinateInnovation, Real.toNNReal_zero, mindActivity] at he
  change P.realPush t i = E.observed.push a t.toNNReal ω (.inr (.inl i))
  linarith

end
end MindFormal.A630NativeMargins

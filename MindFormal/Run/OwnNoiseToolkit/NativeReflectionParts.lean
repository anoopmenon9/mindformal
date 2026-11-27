import MindFormal.Run.PhysicalGlobalFields
import MindFormal.Tools.OwnNoiseToolkit.FVParts
set_option linter.style.header false

/-! The actual reflection regulator remains a continuous monotone
finite-variation path. Only the integrating factor is changed to a time
density; the regulator is integrated against its own vector measure. -/
namespace MindFormal.OwnNoiseToolkit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem native_push_boundedVariation (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (H : ℝ≥0) : BoundedVariationOn (fun t ↦ G.push t i) (Icc 0 H) := by
  have hm := (physicalGlobal_push_properties G i).2.1
  exact (hm.monotoneOn (Icc 0 H)).boundedVariationOn (C := G.push H i)
    (fun t ht ↦ by
      rw [abs_of_nonneg (by
        calc
          0 = G.push 0 i := (physicalGlobal_push_properties G i).1.symm
          _ ≤ G.push t i := hm bot_le)]
      exact hm ht.2)

/-- The genuine reflection Stieltjes integral has its by-parts form.
No absolutely continuous reflection premise enters. -/
theorem native_push_parts (G : PhysicalGlobalData N n T Λ) (i : Fin N) (H : ℝ≥0)
    (w : ℝ≥0 → ℝ) (hw : BoundedVariationOn w (Icc 0 H))
    (hc : ContinuousOn w (Icc 0 H)) :
    StieltjesParts.localIntegral H (fun t ↦ G.push t i) w =
      w H * G.push H i - StieltjesParts.localIntegral H w (fun t ↦ G.push t i) := by
  have hp := continuous_fv_parts H (fun t ↦ G.push t i) w
    (native_push_boundedVariation G i H)
    ((continuous_apply i).comp G.push.continuous).continuousOn hw hc
  rw [(physicalGlobal_push_properties G i).1, zero_mul, sub_zero] at hp
  exact hp.trans (by ring)

/-- Merely integrable loss is enough for the native reflection correction.
The right side converts only d(exp ∫loss) to loss*exp(∫loss) dt. -/
theorem native_push_accumulatedLoss_parts (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (H : ℝ≥0) (loss : ℝ → ℝ)
    (hi : IntervalIntegrable loss volume 0 H) :
    StieltjesParts.localIntegral H (fun t ↦ G.push t i)
      (fun t ↦ integratedLossFactor loss t) =
      integratedLossFactor loss H * G.push H i -
        ∫ s in (0 : ℝ)..(H : ℝ), G.push s.toNNReal i * (loss s * integratedLossFactor loss s) := by
  have hr := accumulatedLoss_factor H loss hi (fun t ↦ G.push t i)
    ((continuous_apply i).comp G.push.continuous).continuousOn
  rw [native_push_parts G i H _ hr.2.1 hr.1, hr.2.2]

end
end MindFormal.OwnNoiseToolkit

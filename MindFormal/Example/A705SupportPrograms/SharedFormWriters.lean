import MindFormal.Example.A705SupportPrograms.SharedFormRun
import MindFormal.Run.A617PaperConsumers.FormationKernel
import MindFormal.Run.A617PaperConsumers.FormationBarriers
import MindFormal.Run.A617PaperConsumers.FormationTargets
import MindFormal.Run.A695LogicPaper.TC7TraceBounds
import MindFormal.Tools.A617PaperConsumers.Contraction
import MindFormal.Run.OwnCorridor

set_option linter.style.header false
set_option linter.style.longLine false

/-! The shared completion's writers on any run: Equation II's complete relation drift with the
constant gain `.01`, the prediction error, the raw input, and the loss and forcing of the scalar
contraction; the side contents' zero targets. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)

include hdata

theorem form_gain (s : ℝ) : actualGain G s = 1 / 100 := by
  unfold actualGain; rw [hdata]
  simp [canonicalPresenceData, EquationInstance.drift, mind, A617PaperConsumers.Formation.gain]

theorem form_presence (j : Fin 6) (s : ℝ) : actualPresence G j s = G.r s j () := by
  unfold actualPresence; rw [hdata]
  simp [canonicalPresenceData, EquationInstance.drift, mind, base, A617PaperConsumers.Formation.base,
    RationalMind.toInstance, PhysicalGlobalData.r]

theorem form_error (i : Fin 6) (s : ℝ) :
    actualError G i s = A617PaperConsumers.Formation.drive (G.input s i) (G.pulse s i) (G.v s i) -
      ∑ k, G.W s i k * G.x s k := by
  unfold actualError; rw [hdata]; rfl

/-- Equation II on the shared completion: `.01[.01 r_j E_i + .99 x_i (r_j - W_ij)]`. -/
theorem form_drift (i j : Fin 6) (s : ℝ) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) =
      (1 / 100) * ((1 / 100) * G.r s j () * actualError G i s +
        (99 / 100) * G.x s i * (G.r s j () - G.W s i j)) := by
  rw [actual_writer_drift, form_gain G hdata, form_presence G hdata]
  have hβ := (physical_constants G hdata).2.2.2.2
  unfold writerFactor
  rw [hβ]
  change 1 / 100 * ((1 - 99 / 100) * G.r s j () * actualError G i s +
    99 / 100 * G.x s i * (G.r s j () - G.W s i j)) = _
  ring

theorem form_raw (i : Fin 6) (s : ℝ) :
    G.J s i = max (A617PaperConsumers.Formation.drive (G.input s i) (G.pulse s i) (G.v s i) +
      G.r s i () / 1000 + ∑ k, G.W s i k * G.x s k) 0 := by
  unfold PhysicalGlobalData.J
  rw [hdata]
  norm_num [assembledInputs, rawInput, canonicalPresenceData, mind, base,
    A617PaperConsumers.Formation.base, RationalMind.toInstance, EquationInstance.drift,
    positivePartTransform, oneContentDriftData, PhysicalGlobalData.r, PhysicalGlobalData.v,
    PhysicalGlobalData.W, PhysicalGlobalData.x]
  congr 1
  ring

theorem form_target (i : Fin 6) (s : ℝ) : G.target i s = normalizedTarget 1 (1 / 10) (G.J s) i := by
  have hc := physical_constants G hdata
  change normalizedTarget G.data.activity.σ G.data.activity.g (G.J s) i = _
  rw [hc.2.1, hc.2.2.1]

theorem form_loss (i : Fin 6) (s : ℝ) : ProjectedHistory.loss G i s = (1 / 100) * ((99 / 100) * G.x s i) := by
  unfold ProjectedHistory.loss
  rw [(physical_constants G hdata).2.2.2.2]
  change actualGain G s * _ = _
  rw [form_gain G hdata]

theorem form_forcing (i j : Fin 6) (s : ℝ) :
    A617PaperConsumers.receivingForcing G i j s = (1 / 100) * ((1 / 100) * actualError G i s + (99 / 100) * G.x s i) * G.r s j () := by
  unfold A617PaperConsumers.receivingForcing
  rw [(physical_constants G hdata).2.2.2.2]
  change actualGain G s * _ * actualPresence G j s = _
  rw [form_gain G hdata, form_presence G hdata]
  ring

end
end MindFormal.A705SupportPrograms.Shared

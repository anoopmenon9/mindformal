import MindFormal.Example.A617PaperConsumers.FormationValueCaps
import MindFormal.Run.A617PaperConsumers.FormationFocus
import MindFormal.Run.A617PaperConsumers.FormationKernel
import MindFormal.Run.A617PaperConsumers.FormationTargets

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The exact shared drive, with its moving vector value effect bounded
only after the two complete III equations have been estimated. -/
theorem drive_small_values {ε u q : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hq : q ∈ ({0, 1} : Set ℝ)) (v : Values) (hv : ∀ b, |v b ()| ≤ ε) :
    u + q / 100 ≤ drive u q v ∧ drive u q v ≤ u + q / 100 + ε / 40 := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  have hS : 0 ≤ totalMagnitude v := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS' : totalMagnitude v ≤ 2 * ε := by
    dsimp only [totalMagnitude]
    linarith only [hv 0, hv 1]
  have hr : Saturation.ratio (totalMagnitude v) ≤ totalMagnitude v := by
    unfold Saturation.ratio
    exact (div_le_self hS (by linarith)).trans_eq (by rfl)
  have he : valueEffect v ≤ ε / 50 := by dsimp only [valueEffect]; linarith
  have he0 := (value_effect_bounds v).1
  have hu' := Saturation.ratio_bounds hu
  have hsum : 0 ≤ Saturation.ratio u + q / 100 := by linarith
  have hsum' : Saturation.ratio u + q / 100 ≤ 101 / 100 := by linarith
  have hp := mul_le_mul hsum' he he0 (by norm_num : (0 : ℝ) ≤ 101 / 100)
  dsimp only [drive]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hsum he0)
  · nlinarith only [hp, hε]

variable {Ω : Type*} [MeasurableSpace Ω]
    (ε noise : ℝ) (hε : 0 < ε) (hs : 0 < noise)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (W : ConstructedWorld (mind ε noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld ε noise hε hs B hB horizon W) ω

theorem presence_eq (t : ℝ) (i : Fin 6) : (G).p t i = (G).r t i () := by
  change (mind ε noise).presence (mindTrace ((G).state t) i) = _
  simp [mind, RationalMind.toInstance, base, PhysicalGlobalData.r]

theorem raw_formula (t : ℝ) (i : Fin 6) :
    (G).J t i = max (drive ((G).input t i) ((G).pulse t i) ((G).v t i) +
      (G).r t i () / 1000 + ∑ j, (G).W t i j * (G).x t j) 0 := by
  have hd : (G).data = canonicalPresenceData (mind ε noise).drift := rfl
  unfold PhysicalGlobalData.J
  rw [hd]
  norm_num [assembledInputs, rawInput, canonicalPresenceData, mind, base,
    RationalMind.toInstance, EquationInstance.drift, positivePartTransform, oneContentDriftData,
    PhysicalGlobalData.r, PhysicalGlobalData.v, PhysicalGlobalData.W, PhysicalGlobalData.x]
  congr 1
  ring

theorem error_formula (t : ℝ) (i : Fin 6) :
    actualError G i t = drive ((G).input t i) ((G).pulse t i) ((G).v t i) -
      ∑ j, (G).W t i j * (G).x t j := rfl

theorem receiving_forcing_formula (t : ℝ) (i j : Fin 6) :
    receivingForcing G i j t = (G).gain t / 100 *
      ((actualError G i t + 99 * (G).x t i) * (G).r t j ()) := by
  unfold receivingForcing
  rw [(physical_constants ε noise hε hs B hB W ω).2.2.2.2,
    presence_eq ε noise hε hs B hB W ω]
  ring

theorem receiving_loss_formula (t : ℝ) (i : Fin 6) :
    ProjectedHistory.loss G i t = (G).gain t / 100 * (99 * (G).x t i) := by
  unfold ProjectedHistory.loss
  rw [(physical_constants ε noise hε hs B hB W ω).2.2.2.2]
  ring

/-- The undivided F1 comparison is valid even at zero receiving activity.
It includes the full prediction error and the actual surprise gain. -/
theorem forcing_band (t : ℝ) (i j : Fin 6) {lo hi : ℝ}
    (hl : 99 * (G).x t i * lo ≤
      (actualError G i t + 99 * (G).x t i) * (G).r t j ())
    (hu : (actualError G i t + 99 * (G).x t i) * (G).r t j () ≤
      99 * (G).x t i * hi) :
    ProjectedHistory.loss G i t * lo ≤ receivingForcing G i j t ∧
      receivingForcing G i j t ≤ ProjectedHistory.loss G i t * hi := by
  rw [receiving_forcing_formula ε noise hε hs B hB W ω,
    receiving_loss_formula ε noise hε hs B hB W ω]
  have hg : 0 ≤ (G).gain t / 100 :=
    div_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 100).trans
      (actual_gain_bounds ε noise hε hs B hB W ω t).1) (by norm_num)
  simpa only [mul_assoc] using And.intro
    (mul_le_mul_of_nonneg_left hl hg) (mul_le_mul_of_nonneg_left hu hg)

end
end MindFormal.A617PaperConsumers.Formation

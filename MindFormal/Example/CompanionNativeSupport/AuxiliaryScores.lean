import MindFormal.Example.CompanionNativeSupport.ReleaseTrade
import MindFormal.Equations.CompanionNativeSupport.FirstClock
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A773ChangeOfMeasure A699Shared
open AccessibleOutcome A705SupportPrograms
open DeterministicBrownianShift.Joint
open scoped NNReal

def activityRow : NoiseRows := .inr (.inl 2)
def valueRow (b : Fin 2) : NoiseRows := .inr (.inr (2,b,()))

def auxActivity (w : CompactSources horizon NoiseRows) : C(HorizonTime (horizon : ℝ), ℝ) :=
  decayScalar horizon 100 0 (loadedCompactPath Shared.amplitude horizon (w activityRow))

def auxScore (c : Bool) (w : CompactSources horizon NoiseRows) :
    C(HorizonTime (horizon : ℝ), ℝ) :=
  if c then auxActivity w else auxActivity w +
    loadedCompactPath Shared.amplitude horizon (w (valueRow 0)) -
      loadedCompactPath Shared.amplitude horizon (w (valueRow 1))

def raceBar (c : Bool) : ℝ := if c then 1/5 else 3/10

theorem auxScore_measurable (c : Bool) : Measurable (auxScore c) := by
  have hm : Measurable auxActivity :=
    (movingScalar_measurable horizon.coe_nonneg 100 (fun _ ↦ 0) intervalIntegrable_const 0).comp
      ((loadedCompactPath_measurable Shared.amplitude horizon).comp
        (measurable_pi_apply activityRow))
  cases c
  · exact (hm.add ((loadedCompactPath_measurable Shared.amplitude horizon).comp
      (measurable_pi_apply (valueRow 0)))).sub
        ((loadedCompactPath_measurable Shared.amplitude horizon).comp
          (measurable_pi_apply (valueRow 1)))
  · exact hm

def readC (c : Bool) (z : MindState (Fin 6) 2 Unit Unit) : ℝ :=
  if c then z (noisyIndex activityRow) else z (noisyIndex activityRow) +
    z (noisyIndex (valueRow 0)) - z (noisyIndex (valueRow 1))

def readCPath (c : Bool) (x : C(HorizonTime (horizon : ℝ), MindState (Fin 6) 2 Unit Unit)) :
    C(HorizonTime (horizon : ℝ), ℝ) :=
  ⟨fun t ↦ readC c (x t), by
    unfold readC
    split_ifs <;> fun_prop⟩

theorem original_aux_driver (w : CompactSources horizon NoiseRows) (j : NoiseRows) :
    pathCoordinate ((auxiliarySystem originalNoisySystem).driver horizon w) (noisyIndex j) =
      loadedCompactPath Shared.amplitude horizon (w j) := by
  ext t
  change (∑ k, originalNoisySystem.matrix (noisyIndex j) k *
      (w k ⟨⟨t,t.property.1⟩,bot_le,t.property.2⟩-w k ⟨0,bot_le,bot_le⟩)) = _
  rw [original_noisy_loading]
  rcases j with ij | (i | iba) <;> rfl

theorem original_aux_activity (w : CompactSources horizon NoiseRows) :
    pathCoordinate (physicalPathValue ((auxiliarySystem originalNoisySystem).path horizon w))
        (noisyIndex activityRow) = auxActivity w := by
  have he := auxiliary_activity originalNoisySystem horizon w 2
  have hν : (⟨originalNoisySystem.data.activity.ν,
      originalNoisySystem.data.activity.ν_pos.le⟩ : ℝ≥0) = 100 := by
    apply Subtype.ext
    norm_num [originalNoisySystem,originalPathSystem,canonicalPresenceData,Shared.mind,
      Shared.base,A617PaperConsumers.Formation.base,RationalMind.toInstance,EquationInstance.drift]
  have hs : mindActivity originalNoisySystem.start.val 2 = 0 := by
    norm_num [originalNoisySystem,originalPathSystem,mindActivity,
      A617PaperConsumers.Formation.start,A617PaperConsumers.Formation.initial]
  rw [hν,hs] at he
  change _ = decayScalar horizon (100 : ℝ≥0) 0
    (pathCoordinate ((auxiliarySystem originalNoisySystem).driver horizon w)
      (noisyIndex activityRow)) at he
  rw [original_aux_driver w activityRow] at he
  exact he

theorem original_aux_value (w : CompactSources horizon NoiseRows) (b : Fin 2) :
    pathCoordinate (physicalPathValue ((auxiliarySystem originalNoisySystem).path horizon w))
        (noisyIndex (valueRow b)) =
      loadedCompactPath Shared.amplitude horizon (w (valueRow b)) := by
  ext t
  have he := auxiliary_value originalNoisySystem horizon w 2 b () t
  have hs : originalNoisySystem.start.val (noisyIndex (valueRow b)) = 0 := by
    norm_num [originalNoisySystem,originalPathSystem,noisyIndex,valueRow,
      A617PaperConsumers.Formation.start,A617PaperConsumers.Formation.initial]
  have hd := congrArg (fun f : C(HorizonTime (horizon : ℝ), ℝ) ↦ f t)
    (original_aux_driver w (valueRow b))
  change _ = _ + _ at he
  rw [show originalNoisySystem.start.val (.inr (.inr (.inl (2,b,())))) = 0 from hs,
    zero_add] at he
  exact he.trans hd

/-- Both auxiliary C scores are explicit functions of the original
activity and signed value source paths. -/
theorem original_aux_score (w : CompactSources horizon NoiseRows) (c : Bool) :
    readCPath c (physicalPathValue ((auxiliarySystem originalNoisySystem).path horizon w)) =
      auxScore c w := by
  have hx := original_aux_activity w
  have hp := original_aux_value w 0
  have hm := original_aux_value w 1
  ext t
  cases c
  · exact congrArg (fun f : C(HorizonTime (horizon : ℝ), ℝ) ↦ f t)
      (congrArg₂ (fun a b : C(HorizonTime (horizon : ℝ), ℝ) ↦ a-b)
        (congrArg₂ (fun a b : C(HorizonTime (horizon : ℝ), ℝ) ↦ a+b) hx hp) hm)
  · exact congrArg (fun f : C(HorizonTime (horizon : ℝ), ℝ) ↦ f t) hx

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline

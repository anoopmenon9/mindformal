import MindFormal.Run.A617Choice.WorldPrefix
import MindFormal.Run.SupportHistory
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Primitive common additive sources and a common pre-cut world determine
one preparation, even when later delivered menus differ. -/
theorem experiments_world_before (E F : StateExperiment Ω N n T Λ J)
    (hm : E.mind = F.mind) (hb : E.ground = F.ground)
    (hs : ∀ ω, E.start.state ω = F.start.state ω)
    (K : ConstantInstanceNoise E.mind) (H : ℝ≥0)
    (hHE : H ≤ E.horizon) (hHF : H ≤ F.horizon)
    (he : ∀ ω t, t ∈ Ico (0 : ℝ) H → ∀ h,
      E.world.world t h ω = F.world.world t h ω) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ∈ Icc (0 : ℝ) H,
      (E.supportHistory ω).state t = (F.supportHistory ω).state t := by
  classical
  let L : ConstantInstanceNoise F.mind := {
    matrix := K.matrix
    constant := by intro z; rw [ ← hm]; exact K.constant z }
  have hgF : ∀ᵐ ω ∂E.ground.μ, F.own.data.toPhysicalNoiseData.Good ω := by
    rw [hb]
    exact physicalBrownian_good_ae F.own.data.toPhysicalNoiseData
  have hwF : ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ F.horizon, ∀ c,
      F.ownPath t ω c = loadedSum (L.matrix c) F.ground.brownian t ω := by
    rw [hb]
    exact F.ownPath_constant L
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    hgF, E.ownPath_constant K, hwF] with ω hgE hgF hwE hwF
  apply global_world_before (E.supportHistory ω) (F.supportHistory ω) H ?_ (hs ω) ?_ ?_ ?_ ?_
  · change canonicalPresenceData E.mind.drift = canonicalPresenceData F.mind.drift
    rw [hm]
  · intro t ht
    ext c
    rw [E.own_driver_eq hgE, F.own_driver_eq hgF,
      hwE t (ht.trans hHE) c, hwF t (ht.trans hHF) c]
    simp only [L, hb]
  · exact congrArg EquationInstance.pause hm
  · exact congrArg EquationInstance.reads hm
  · intro t ht h
    change (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0) =
      (if F.own.data.toPhysicalNoiseData.Good ω then _ else 0)
    rw [ite_eq_left hgE, ite_eq_left hgF]
    exact he ω t ht h

end
end MindFormal.A617Choice

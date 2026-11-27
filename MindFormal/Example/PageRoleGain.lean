import MindFormal.Example.PageRoleWorld
import MindFormal.Example.PageGain
set_option linter.style.header false

/-! Both value elements and the actual varying gain in the role construction. -/
namespace MindFormal.PageRole
noncomputable section
open Set MeasureTheory PageFamily Filter Topology
open scoped NNReal BigOperators

abbrev valueCorrection (π : Equiv.Perm (Fin 11)) := PageFamily.valueCorrection (parameters π)

theorem residual_eq (π : Equiv.Perm (Fin 11)) (u : Fin 11 → ℝ)
    (z : MindState (Fin 11) 2 Unit Unit) (hz : PhysicalMindState z) (b : Fin 2) :
    assembledResidual (canonicalPresenceData (mind (parameters π)).drift) u z () b =
      PageDelivery.roleDelivery u b + valueCorrection π z b :=
  PageFamily.residual_eq (parameters π) rfl u z hz b

variable {Ω : Type*} [MeasurableSpace Ω] (π : Equiv.Perm (Fin 11))
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B) (taught : Option Bool)

local notation "P" => parameters π
local notation "W" => world π taught B
local notation "E" => experimentWorld P B hB allEnd W

/-- The gain is not merely allowed to vary: on the original own run it
equals ℓ at zero and exceeds ℓ at a positive time in the first word display.
Continuity of the complete value correction proves this without billing or
bounding either value innovation. -/
theorem gain_nonconstant :
    ∀ᵐ ω ∂B.μ, actualGain ((E).supportHistory ω) 0 = (P).m ∧
      ∃ t ∈ Ioc (0 : ℝ) (1 / 10), (P).m < actualGain ((E).supportHistory ω) t := by
  filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hgood
  let G := (E).supportHistory ω
  let hist := ((G.toFinite allEnd).coupledHistory false).val
  have hc : ChronologicalHistory hist := ((G.toFinite allEnd).coupledHistory false).property
  have hi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) allEnd) :
      G.input t = strictPastInput (W).world t hist ω :=
    input_from_native_history P B hB allEnd W ω hgood allEnd t ht
  have hi0 : G.input 0 = 0 := by
    rw [hi ⟨le_rfl, allEnd.coe_nonneg⟩, world_zero π taught B hist hc ω]
  apply gain_nonconstant_of_input P B hB allEnd W ω rfl rfl (by norm_num) hi0
  intro t ht
  have ht1 := ht.2
  have htT : t ≤ acquisitionEnd := ht1.trans (by norm_num [acquisitionEnd])
  have htH : t ≤ allEnd := ht1.trans (by norm_num [allEnd, acquisitionEnd, queryLength])
  have hdisplay : display π taught t (π 0) = 1 := by
    have hp := Page.pulse_value pulseStart pulseEnd (displayVector π taught)
      pulse_order pulse_disjoint (k := 0) (t := t)
      (by norm_num [pulseStart, pulseEnd, startTick, endTick]; exact ht)
    change Page.stepSignal _ _ _ _ = _
    change Page.stepSignal (Page.pulseCut pulseStart pulseEnd)
      (Page.pulseJump (displayVector π taught)) t (π 0) = 1
    rw [hp]
    simp [displayVector, mask]
  have hu : 1 ≤ G.input t (π 0) := by
    rw [hi ⟨ht.1.le,htH⟩]
    have hh := (world_acquisition π taught B t htT hist ω (π 0)).1
    rw [hdisplay] at hh
    linarith
  exact hu.trans
    (Finset.single_le_sum (fun j _ ↦ G.input_nonneg t j) (Finset.mem_univ (π 0)))

end
end MindFormal.PageRole

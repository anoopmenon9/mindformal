import MindFormal.Example.PageReductions.PreparationPrefix
import MindFormal.Example.PageReductions.FlatQuiet
set_option linter.style.header false

/-! R3 changes the sensory calendar at its native preparation stop.
Constant positive loadings give identical realized drivers on both schedule
constructions; uniqueness therefore preserves every prepared coordinate. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem schedule_drivers (P : Flat.Parameters N)
    (B : EquationGround Ω (Flat.Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W V : ConstructedWorld (Flat.mind P) B) :
    ∀ᵐ ω ∂B.μ, ∀ t ≤ H,
      ((Flat.experimentWorld P B hB H W).supportHistory ω).driver t =
        ((Flat.experimentWorld P B hB H V).supportHistory ω).driver t := by
  let E := Flat.experimentWorld P B hB H W
  let E' := Flat.experimentWorld P B hB H V
  filter_upwards [E.ownPath_constant (Flat.constantNoise P),
    E'.ownPath_constant (Flat.constantNoise P),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae E'.own.data.toPhysicalNoiseData] with ω he he' hg hg' t ht
  funext c
  rw [E.own_driver_eq hg,E'.own_driver_eq hg',he t ht,he' t ht]
  rfl

set_option maxHeartbeats 500000 in
-- Elaboration must unfold the constructed world and its native state adapters.
/-- The two displayed worlds have one common past, not a reset state.
The only path premise is the tube subsequently discharged by its billed
event; the calendar equality concerns arbitrary histories, not a winner. -/
theorem continuation_prefix (P : Flat.Parameters N)
    (B : EquationGround Ω (Flat.Coord N)) (hB : CompletedEquationGround B)
    (H cap : ℝ≥0) (hcH : cap ≤ H)
    (W V : ConstructedWorld (Flat.mind P) B) (τ : Ω → ℝ≥0)
    (hτ : ∀ ω, τ ω ≤ cap)
    (hbefore : ∀ᵐ ω ∂B.μ, ∀ t ∈ Ico (0 : ℝ) (τ ω),
      ∀ hist hist', ChronologicalHistory hist → ChronologicalHistory hist' →
        strictPastInput W.world t hist ω = strictPastInput V.world t hist' ω)
    {b X : ℝ} (hb : 0 ≤ b) (hX : 1 - P.activity.g + 2 * b ≤ X) (hbar : X < P.attention) :
    ∀ᵐ ω ∂B.μ,
      (∀ t ∈ Icc (0:ℝ) cap, ∀ i,
        |((Flat.experimentWorld P B hB H V).supportHistory ω).driver t.toNNReal
          (.inr (.inl i))| ≤ b) →
      ∀ t ∈ Icc (0:ℝ) (τ ω),
        ((Flat.experimentWorld P B hB H W).supportHistory ω).state t =
          ((Flat.experimentWorld P B hB H V).supportHistory ω).state t := by
  let E := Flat.experimentWorld P B hB H W
  let E' := Flat.experimentWorld P B hB H V
  filter_upwards [schedule_drivers P B hB H W V,hbefore,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae E'.own.data.toPhysicalNoiseData] with ω hw hu hg hg' hx
  have hx' : ∀ t ∈ Icc (0:ℝ) cap, ∀ i,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ b := by
    intro t ht i
    rw [hw t.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr ht.2).trans hcH)]
    exact hx t ht i
  have hq := Flat.quiet_pulse P B hB H W ω hb hX hbar hx'
  have hq' := Flat.quiet_pulse P B hB H V ω hb hX hbar hx
  have hd : (E.supportHistory ω).data = (E'.supportHistory ω).data := by
    change canonicalPresenceData (Flat.mind P).drift = canonicalPresenceData (Flat.mind P).drift
    rfl
  have hs : (E.supportHistory ω).start = (E'.supportHistory ω).start := by
    change (Flat.zeroState : PhysicalState N 1 Unit Unit) = Flat.zeroState
    rfl
  apply quiet_prefix (E.supportHistory ω) (E'.supportHistory ω) (τ ω) hd hs
    (fun t ht ↦ hw t (ht.trans ((hτ ω).trans hcH)))
  · intro t ht
    have htc : t ∈ Icc (0:ℝ) cap := ⟨ht.1,ht.2.le.trans (by exact_mod_cast hτ ω)⟩
    rw [Flat.input_from_native_history P B hB H W ω hg cap t htc,
      Flat.input_from_native_history P B hB H V ω hg' cap t htc]
    exact hu t ht _ _ (((E.supportHistory ω).toFinite cap).coupledHistory false).property
      (((E'.supportHistory ω).toFinite cap).coupledHistory false).property
  · intro t ht
    have htc : t ∈ Icc (0:ℝ) cap := ⟨ht.1,ht.2.le.trans (by exact_mod_cast hτ ω)⟩
    exact ⟨hq t htc,hq' t htc⟩

end
end MindFormal.PageReductions.Preparation

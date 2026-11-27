import MindFormal.Run.GroupsWorld.GroupPrograms
import MindFormal.Run.GroupsWorld.InputAeLocality
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The finite-window native group continuation is constructed from primitive
members and their causal receipt program. Its equation witnesses, native timed
records and feedback identification are outputs on the original ground. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

namespace PrimitiveGroup

theorem Stage.physical (st : G.Stage hB) :
    ∀ᵐ ω ∂μ, ∀ a t, PhysicalMindState (st.state a t ω) := by
  apply ae_all_iff.mpr
  intro a
  have hp (k : ℕ) := ((st.response a).finite k).physical
    (progressive_group_apply st.input_progressive a)
    (locallyBounded_group_apply st.input_locallyBounded a)
    (fun l ↦ ((G.admission a).rate_positive l).le) (G.start_physical a)
  filter_upwards [(st.response a).identifies, ae_all_iff.mpr hp] with ω hi hω t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  rw [Stage.state, hi k t hk]
  exact hω k t

theorem Stage.initial (st : G.Stage hB) :
    ∀ᵐ ω ∂μ, ∀ a, st.state a 0 ω = G.start a ω := by
  apply ae_all_iff.mpr
  intro a
  have hi := ((st.response a).finite 0).initial
    (progressive_group_apply st.input_progressive a)
    (locallyBounded_group_apply st.input_locallyBounded a)
    ((G.start_physical a).mono fun _ h ↦ h.1)
  filter_upwards [(st.response a).identifies, hi] with ω hid hinit
  exact (hid 0 0 (by norm_num)).trans hinit

/-- This structure is a constructed output, never a primitive group premise.
Its member witnesses retain the original full rows and all state cutoffs. -/
structure FiniteNativeContinuation (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) where
  carrier : G.Stage hB
  input_own : ∀ᵐ ω ∂μ, ∀ t, carrier.input t ω =
    G.world.read t (fun a ↦ carrier.records H ω a false) ω
  mode_own : ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure,
    carrier.mode t ω = fun a ↦
      residualPulse (G.pulseRemaining a ω) ((G.member a).pause true)
        (carrier.records H ω a true).val t

theorem exists_finite_native_continuation [ℱ.IsRightContinuous]
    (G : PrimitiveGroup μ ℱ A N n V Λ J) (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    Nonempty (FiniteNativeContinuation G hB H) := by
  refine ⟨⟨G.finalStage hB H hnull, ?_, ?_⟩⟩
  · filter_upwards [G.ae_agree hB H hnull] with ω hag t
    exact final_input_own H hnull hag t
  · filter_upwards [G.ae_agree hB H hnull] with ω hag
    exact final_mode_own H hnull hag

end PrimitiveGroup
end
end MindFormal.GroupsWorld

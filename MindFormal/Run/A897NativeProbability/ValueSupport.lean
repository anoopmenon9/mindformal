import MindFormal.Tools.A897NativeProbability.ValueControl
import MindFormal.Run.A897NativeProbability.AllHorizon
import MindFormal.Tools.GroupsWorld.OccupationCoverage
set_option linter.style.header false

/-! Joint value-Wiener tubes survive a finite localization of the actual
native path and its actual feedback input. This uses no deterministic
bound over unused histories. Steering by the inverse value loading and
identifying a robust native word inside the controlled tube remain owed. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open DeterministicBrownianShift.Joint
open scoped NNReal Topology

variable {Ω A K : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- State exits and positive-occupation input stops of the ACTUAL run.
The same level is eventually sufficient on each finite horizon. -/
def observedLocalization (R : ObservedContinuation μ ℱ A N n V Λ K)
    (H : ℝ≥0) (k : ℕ) : Set Ω :=
  {ω | ∀ a, (H : WithTop ℝ≥0) < exitTime (R.path a) k ω ∧
    (H : WithTop ℝ≥0) < occupationStop (fun t ω ↦ R.input t ω a) k ω}

theorem observedLocalization_eventually (R : ObservedContinuation μ ℱ A N n V Λ K) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∀ᶠ k : ℕ in atTop, ω ∈ observedLocalization R H k := by
  filter_upwards [R.input_locallyBounded] with ω hω H
  obtain ⟨U, hU⟩ := hω (H + 1)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge U
  have hs : ∀ᶠ k : ℕ in atTop, ∀ a,
      (H : WithTop ℝ≥0) < exitTime (R.path a) k ω :=
    eventually_all.mpr fun a ↦ eventually_lt_exitTime (R.continuous a ω) H
  filter_upwards [eventually_ge_atTop n₀, hs] with k hnk hk
  exact fun a ↦ ⟨hk a, by
    have hbound : ∀ t ≤ H + 1, ‖R.input t ω a‖ ≤ (k : ℝ≥0) := by
      intro t ht
      exact (norm_le_pi_norm (R.input t ω) a).trans
        ((hU t ht).trans (hn₀.trans (by exact_mod_cast hnk)))
    have ho := le_occupationStop_of_bound (progressive_group_apply R.input_progressive a)
      k ω hbound
    exact (WithTop.coe_lt_coe.mpr (lt_add_one H)).trans_le ho⟩

theorem observedLocalization_coverage (R : ObservedContinuation μ ℱ A N n V Λ K) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ k : ℕ, ω ∈ observedLocalization R H k := by
  filter_upwards [observedLocalization_eventually R] with ω hω H
  exact (hω H).exists

theorem observedLocalization_measurable [ℱ.IsRightContinuous]
    (R : ObservedContinuation μ ℱ A N n V Λ K) (H : ℝ≥0) (k : ℕ) :
    MeasurableSet (observedLocalization R H k) := by
  have hs (a : A) : MeasurableSet {ω | (H : WithTop ℝ≥0) < exitTime (R.path a) k ω} := by
    have h := (isStoppingTime_exitTime (R.adapted a) (R.continuous a) k) H
    simpa only [compl_ofPred, not_le] using (ℱ.le H) _ h.compl
  have hu (a : A) : MeasurableSet {ω | (H : WithTop ℝ≥0) <
      occupationStop (fun t ω ↦ R.input t ω a) k ω} := by
    have h := (isStoppingTime_occupationStop (progressive_group_apply R.input_progressive a) k) H
    simpa only [compl_ofPred, not_le] using (ℱ.le H) _ h.compl
  change MeasurableSet {ω | ∀ a, (H : WithTop ℝ≥0) < exitTime (R.path a) k ω ∧
    (H : WithTop ℝ≥0) < occupationStop (fun t ω ↦ R.input t ω a) k ω}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun a ↦ (hs a).inter (hu a)

variable [IsProbabilityMeasure μ] {E J : Type*} [MeasurableSpace E] [Fintype J]
  {Bv : J → ℝ≥0 → Ω → ℝ}

/-- First native consumer of the joint-independence and nonuniform
positive-fiber argument. Primitive environment-dependent Wiener tubes
meet SOME finite native state/input localization with positive mass.
No native success, word, silence, or positive base is supplied or concluded. -/
theorem localized_frozen_value_tube_positive
    (R : ObservedContinuation μ ℱ A N n V Λ K)
    (hBv : BrownianFiltration μ ℱ Bv) (H : ℝ≥0)
    {env : Ω → E} (he : Measurable env)
    (hi : IndepFun env (fun ω j t ↦ Bv j t ω) μ)
    (w : E → J → C(Icc (0 : ℝ≥0) H, ℝ)) (hw : Measurable w)
    (hw0 : ∀ᵐ e ∂μ.map env, ∀ j, w e j ⟨0, bot_le, bot_le⟩ = 0)
    (ε : E → ℝ) (hε : Measurable ε) (hε0 : ∀ᵐ e ∂μ.map env, 0 < ε e) :
    ∃ k : ℕ, 0 < μ ({ω | ‖sourcePaths hBv H ω - w (env ω)‖ < ε (env ω)} ∩
      observedLocalization R H k) := by
  apply positive_finite_localization
    (frozen_value_tube_positive hBv H he hi w hw hw0 ε hε hε0)
  filter_upwards [observedLocalization_coverage R] with ω hω _
  exact hω H

end
end MindFormal.A897NativeProbability

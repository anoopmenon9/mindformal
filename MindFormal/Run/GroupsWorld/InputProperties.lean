import MindFormal.Run.GroupsWorld.InputRealization
set_option linter.style.header false

/-! Uniqueness and pathwise transfer for native receipt localization.
The frozen finite-horizon realization agrees with one bounded native equation
on each almost-sure path, without requiring an integrable input bound. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ} {u q : ℝ≥0 → Ω → C → ℝ}

namespace NativeInputRealization

theorem same_as_bounded (r : NativeInputRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ t, r.path t ω = (r.bounded k).path t ω := by
  filter_upwards [r.identifies, hlocal, r.frozen hu hlocal,
    ae_all_iff.mpr fun k ↦ (r.bounded k).frozen] with ω hi hl hf hbf
  obtain ⟨k, hk⟩ := occupationStop_coverage hu ω hl H
  refine ⟨k, fun t ↦ ?_⟩
  calc
    r.path t ω = r.path (min t H) ω := (hf t).symm
    _ = (r.bounded k).path (min t H) ω :=
      hi k _ ((WithTop.coe_le_coe.mpr (min_le_right t H)).trans hk.le)
    _ = (r.bounded k).path t ω := hbf k t

theorem transfer (r : NativeInputRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (P : (ℝ≥0 → MindState C n V Λ) → Prop)
    (hP : ∀ k, ∀ᵐ ω ∂μ, P (fun t ↦ (r.bounded k).path t ω)) :
    ∀ᵐ ω ∂μ, P (fun t ↦ r.path t ω) := by
  filter_upwards [r.same_as_bounded hu hlocal, ae_all_iff.mpr hP] with ω hs hp
  obtain ⟨k, hk⟩ := hs
  rw [show (fun t ↦ r.path t ω) = (fun t ↦ (r.bounded k).path t ω) from funext hk]
  exact hp k

theorem activity_nonneg (r : NativeInputRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, ∀ t i, 0 ≤ mindActivity (r.path t ω) i := by
  apply r.transfer hu hlocal (fun p ↦ ∀ t i, 0 ≤ mindActivity (p t) i)
  intro k
  filter_upwards [(r.bounded k).floor_nonneg] with ω hω t i
  exact hω t (.inr (.inl i)) rfl

theorem unique [ℱ.IsRightContinuous]
    (r r' : NativeInputRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ t, r.path t ω = r'.path t ω := by
  have he (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ occupationStop u k ω →
        (r.bounded k).path t ω = (r'.bounded k).path t ω := by
    apply (r.bounded k).eq_of_agree_until (r'.bounded k)
      (isStoppingTime_occupationStop hu k) hnull
    exact .of_forall fun z _ ↦
      ⟨(r.drift_eq k z _).trans (r'.drift_eq k z _).symm,
        (r.amp_eq k z _).trans (r'.amp_eq k z _).symm⟩
  filter_upwards [r.identifies, r'.identifies, hlocal, ae_all_iff.mpr he]
    with ω hi hi' hl hc t
  obtain ⟨k, hk⟩ := occupationStop_coverage hu ω hl t
  exact (hi k t hk.le).trans ((hc k t hk.le).trans (hi' k t hk.le).symm)

end NativeInputRealization
end
end MindFormal.GroupsWorld

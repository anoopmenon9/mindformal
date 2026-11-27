import MindFormal.Run.A699Shared.BoundedActivity
import MindFormal.Run.A699Shared.NativeRace
import MindFormal.Tools.A699Shared.RecruitmentProbability
import MindFormal.Tools.A699Shared.QuorumClock
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- SF13 for a complete native learner after any finite trigger cut.
Takes a global activity-loading bound and the printed post-trigger target
certificate while total activity remains safe. Provides completion at the
common random deadline at the explicit rise time and original-noise
price. The entry state, full targets, continuing writers and native modes
are those of the supplied complete experiment. -/
theorem native_recruitment (a : A) (concept : I ↪ Fin (N a))
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    {G H h : ℝ≥0} (hG : 0 < G) (hh : 0 < h)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl (concept i))) j) ^ 2 ≤ G ^ 2)
    {rise need d safe : ℝ} (hneed : 0 ≤ need) (hd : 0 < d)
    (hrise : need + d < rise)
    (htime : riseDuration (nativeRate E a) rise need d ≤ h)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτH : ∀ ω, τ ω + h ≤ H) {S : Set Ω} (hS : MeasurableSet[hτ.measurableSpace] S)
    {m : ℕ} (hm : m ≤ Fintype.card I)
    (hentry : ∀ᵐ ω ∂μ, ω ∈ S → (m : ℝ) * need ≤
      ∑ i, activity E.observed a (τ ω) ω (concept i))
    (hgap : safe < (m : ℝ) * need - Fintype.card I * d)
    (good : Set Ω) {ε : ℝ} (hε : μ.real (S \ good) ≤ ε)
    (hT : ∀ ω ∈ good, ∀ s : ℝ≥0, τ ω ≤ s → s ≤ τ ω + h →
      safe ≤ ∑ i, activity E.observed a s ω (concept i) →
        ∀ i, rise ≤ target E.observed a s ω (concept i)) :
    max 0 (μ.real S - ε - 2 * Fintype.card I *
      Real.exp (-d ^ 2 / (8 * ReflectedOU.clock (nativeRate E a) G h))) ≤
    μ.real {ω | ∀ i, need ≤ activity E.observed a (τ ω + h) ω (concept i)} := by
  have hn := fun i ↦ native_energy_coordinate_bound E a (.inr (.inl (concept i))) G (hbound i)
  have hp := recruitment_probability hB hh (E.observed.member a).activity.ν_pos
    (show (0 : ℝ) < G from hG) hneed hd hrise htime
    (fun ω i ↦ nativeActivityPath E a (concept i) H ω)
    (fun ω i ↦ nativeDriver E a (.inr (.inl (concept i))) H ω)
    (fun ω i s ↦ target E.observed a s.toNNReal ω (concept i))
    (fun i ↦ boundedNativeRow E a (.inr (.inl (concept i))) G H)
    (fun i ↦ boundedNativeRow_energy_le E a (.inr (.inl (concept i))) G H (hbound i))
    (ae_all_iff.mpr fun i ↦ native_adapted_activity_dynamics E a (concept i) H
      (hfloor i) (hupper i))
    (ae_all_iff.mpr fun i ↦ nativeDriver_bounded E a (.inr (.inl (concept i))) G H (hn i))
    hτ hτH hS hm ?_ hgap good hε ?_
  · simp only [nativeActivityPath, ContinuousMap.coe_mk, ← NNReal.coe_add,
      Real.toNNReal_coe] at hp
    convert hp using 1
    rfl
  · simpa only [nativeActivityPath, ContinuousMap.coe_mk, Real.toNNReal_coe] using hentry
  · intro ω hω s hs he hsafe i
    have hc : (⟨s, s.property.1⟩ : ℝ≥0) = s.val.toNNReal :=
      Subtype.ext (Real.coe_toNNReal _ s.property.1).symm
    apply hT ω hω s.val.toNNReal
    · rw [← hc]
      exact hs
    · rw [← hc]
      exact he
    · exact hsafe

end
end MindFormal.A699Shared

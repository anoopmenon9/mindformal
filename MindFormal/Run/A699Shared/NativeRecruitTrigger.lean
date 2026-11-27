import MindFormal.Run.A699Shared.NativeRecruitment
import MindFormal.Tools.A699Shared.QuorumRecruitment
import MindFormal.Tools.A699Shared.QuorumEdges
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The printed native trigger-to-completion bound. The trigger is the
actual closed quorum clock; its entry total is proved from that contact.
The post-trigger certificate is only required above the protected total,
and the original-row first-exit argument justifies it through completion.
The event on the right is simultaneous completion by the fixed deadline. -/
theorem native_trigger_completion (a : A) (concept : I ↪ Fin (N a))
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    {G t h : ℝ≥0} (hG : 0 < G) (hh : 0 < h)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ∀ s, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a s ω, E.observed.input s ω a, E.observed.rawMode s ω a)
        (.inr (.inl (concept i))) j) ^ 2 ≤ G ^ 2)
    {rise need d safe : ℝ} (hneed : 0 ≤ need) (hd : 0 < d)
    (hrise : need + d < rise) (htime : riseDuration (nativeRate E a) rise need d ≤ h)
    {m : ℕ} (hm : m ≤ Fintype.card I)
    (hgap : safe < (m : ℝ) * need - Fintype.card I * d)
    (good : Set Ω) {ε : ℝ} :
    let X := fun s ω i ↦ activity E.observed a s ω (concept i)
    let τ := cappedQuorumHit X (fun _ ↦ need) m t
    let S := {ω | quorumHit X (fun _ ↦ need) m ω ≤ t}
    μ.real (S \ good) ≤ ε →
    (∀ ω ∈ good, ∀ s : ℝ≥0, τ ω ≤ s → s ≤ τ ω + h →
      safe ≤ ∑ i, X s ω i → ∀ i, rise ≤ target E.observed a s ω (concept i)) →
    max 0 (μ.real S - ε - 2 * Fintype.card I *
      Real.exp (-d ^ 2 / (8 * ReflectedOU.clock (nativeRate E a) G h))) ≤
      μ.real {ω | quorumHit X (fun _ ↦ need) (Fintype.card I) ω ≤ (t + h : ℝ≥0)} := by
  intro X τ S hε hT
  have hc (ω : Ω) : Continuous (fun s ↦ X s ω) :=
    continuous_pi fun i ↦ activity_continuous E.observed a ω (concept i)
  have ha (i : I) : StronglyAdapted ℱ (fun s ω ↦ X s ω i) :=
    activity_adapted E.observed a (concept i)
  have hτ := isStoppingTime_cappedQuorumHit X ha hc (fun _ ↦ need) m t
  have hs : MeasurableSet[hτ.measurableSpace] S :=
    capped_quorum_event_measurable X ha hc (fun _ ↦ need) m t
  have hentry : ∀ᵐ ω ∂μ, ω ∈ S → (m : ℝ) * need ≤ ∑ i, X (τ ω) ω i := by
    filter_upwards [E.observed.physical] with ω hp hω
    exact quorum_total (fun i ↦ (hp a (τ ω)).1 (concept i))
      (cappedQuorumHit_contact X (fun _ ↦ need) m t ω (hc ω) hω)
  have hp := native_recruitment E a concept hfloor hupper (H := t + h)
    hG hh hbound hneed hd hrise htime
    hτ (fun ω ↦ add_le_add (cappedQuorumHit_le X (fun _ ↦ need) m t ω) le_rfl)
    hs hm hentry hgap good hε hT
  apply hp.trans
  apply measureReal_mono (μ := μ)
  intro ω hω
  exact all_high_implies_quorum X hc (fun _ ↦ need) le_rfl ω (τ ω + h) (t + h)
    (add_le_add (cappedQuorumHit_le X (fun _ ↦ need) m t ω) le_rfl) hω

omit [Fintype J] in
/-- Completion of the entire native cohort implies every smaller
quorum by the same deadline, furnishing SF13's corresponding upper
bound without a probabilistic independence assumption. -/
theorem native_completion_upper (a : A) (concept : I ↪ Fin (N a))
    (b : I → ℝ) {m : ℕ} (hm : m ≤ Fintype.card I) (H : ℝ≥0) :
    μ.real {ω | quorumHit (fun t ω i ↦ activity E.observed a t ω (concept i))
      b (Fintype.card I) ω ≤ H} ≤
    μ.real {ω | quorumHit (fun t ω i ↦ activity E.observed a t ω (concept i)) b m ω ≤ H} :=
  quorum_probability_count_mono μ (fun t ω i ↦ activity E.observed a t ω (concept i))
    (fun ω ↦ continuous_pi fun i ↦ activity_continuous E.observed a ω (concept i)) b hm H

end
end MindFormal.A699Shared

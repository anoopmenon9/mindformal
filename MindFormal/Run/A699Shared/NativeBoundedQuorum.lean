import MindFormal.Run.A699Shared.OrthogonalActivities
import MindFormal.Run.A699Shared.BoundedActivity
import MindFormal.Tools.A699Shared.DependentQuorum
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- SF11's dependence-free guarded bound for arbitrary native adapted
activity rows with the printed global norm bounds. Guard retention is
proved using their original fresh stopped martingale increments. No
constant norm, orthogonality or Gaussian replacement is used. The
individual actual passage probabilities can be bounded by any valid
scalar passage certificate before applying this bound. -/
theorem native_bounded_quorum_guard_bounds (a : A) (concept : I ↪ Fin (N a))
    (hfloor : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hupper : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    {H : ℝ≥0} (hH : 0 < H) (G : I → ℝ≥0) (hG : ∀ i, 0 < G i)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl (concept i))) j) ^ 2 ≤ G i ^ 2)
    (d guard need : I → ℝ) (hd : ∀ i, 0 < d i) (hg : ∀ i, 0 ≤ guard i)
    (h0 : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) ≤ guard i)
    (hmargin : ∀ i, need i + d i ≤ guard i *
      Real.exp (-(E.observed.member a).activity.ν * H))
    {m : ℕ} (hm : 0 < m) (hN : m ≤ Fintype.card I) :
    max 0 ((∑ i, (1 - keepPrice (E.observed.member a).activity.ν (G i) H (d i)) *
      μ.real {ω | levelHit (fun t ω ↦ activity E.observed a t ω (concept i))
        (guard i) ω ≤ H}) - ((m : ℝ) - 1)) / (Fintype.card I - m + 1 : ℝ) ≤
      μ.real {ω | quorumHit (nativeActivities E a concept) need m ω ≤ H} ∧
    μ.real {ω | quorumHit (nativeActivities E a concept) need m ω ≤ H} ≤
      min 1 ((∑ i, μ.real {ω | levelHit
        (fun t ω ↦ activity E.observed a t ω (concept i)) (need i) ω ≤ H}) / m) := by
  apply bounded_quorum_guard_bounds hB hH (E.observed.member a).activity.ν_pos
    (fun i ↦ G i) d guard need hG hd hg (nativeActivities E a concept)
    (nativeActivities_adapted E a concept) (nativeActivities_continuous E a concept)
    (fun ω i ↦ nativeDriver E a (.inr (.inl (concept i))) H ω)
    (fun ω i s ↦ target E.observed a s.toNNReal ω (concept i))
    (fun i ↦ boundedNativeRow E a (.inr (.inl (concept i))) (G i) H)
    (fun i ↦ boundedNativeRow_energy_le E a (.inr (.inl (concept i))) (G i) H (hbound i))
    (ae_all_iff.mpr fun i ↦ native_adapted_activity_dynamics E a (concept i) H
      (hfloor i) (hupper i))
    (ae_all_iff.mpr fun i ↦ nativeDriver_bounded E a (.inr (.inl (concept i))) (G i) H
      (native_energy_coordinate_bound E a (.inr (.inl (concept i))) (G i) (hbound i)))
    (Filter.Eventually.of_forall fun _ _ _ ↦ le_max_right _ _) h0 hmargin hm hN

end
end MindFormal.A699Shared

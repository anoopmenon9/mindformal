import MindFormal.Example.A699Shared.SupportRecords
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SameSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem shared_primitives (joint : Bool) (e : Scale) :
    (mind joint e).drift = (mind false unitScale).drift ∧
    (mind joint e).reads = (mind false unitScale).reads ∧
    (mind joint e).pause = (mind false unitScale).pause ∧
    (mind joint e).sensed = (mind false unitScale).sensed ∧
    (∀ u, (mind joint e).delivery u = 0) ∧
    (∀ z, (mind joint e).gain z = 1) :=
  ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Loading sizes of every required noisy scalar coordinate. The joint
and independent variants have identical positive marginal sizes at the
same scale; only their original source map differs. -/
theorem loading_sizes (joint : Bool) (e : Scale) (q) :
    (∀ i, ∑ j, (mind joint e).amplitude q (.inr (.inl i)) j ^ 2 = e.val ^ 2) ∧
    (∀ i k, ∑ j, (mind joint e).amplitude q (.inl (i,k)) j ^ 2 = e.val ^ 2) ∧
    (∀ i b a, ∑ j, (mind joint e).amplitude q (.inr (.inr (.inl (i,b,a)))) j ^ 2 = e.val ^ 2) := by
  cases joint <;>
    simp [mind, PageReductions.Flat.mind, PageReductions.Flat.matrix, flat, source]

/-- G07 public construction. Takes only an original completed finite-source
Brownian ground. Provides admitted complete homogeneous CT1 experiments,
the same prepared feature/input/incoming-link data, a strictly different
actual arrival probability at two positive loading sizes, and a strictly
different actual first-label probability under joint versus independent
noise with every marginal size unchanged. The entering target is above the
bar, both entering activities are below it, focus is unqualified by its
actual read, and no primary delivery occurs. All II/III/D4 writes and both
native clocks continue; links and values have no boundaries.

Scope: these are the two asserted counterexamples, not a universal formula
for arbitrary minds. The short-window estimate and original-source tubes
prove the strict inequalities; no acquired-success, frozen target, winner,
desired probability or law identification is a premise. Sol can reuse
`arrival_upper`, `arrival_positive`, `firstBy_of_isolated_arrival`, or the
explicit family. `firstBy` keeps no-action mass, and its measurability and
identification with actual IV/V records are proved in `SupportRecords`. -/
theorem same_support_witness (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (∀ joint e, InstanceAdmission (mind joint e) ∧
      (data joint e G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
      (mind joint e).drift = (mind false unitScale).drift ∧
      (mind joint e).reads = (mind false unitScale).reads ∧
      (∀ ω, (global joint e G hG ω).state 0 = startValue) ∧
      (∀ i, bar < normalizedTarget (mind joint e).activity.σ (mind joint e).activity.g
        (assembledInputs (canonicalPresenceData (mind joint e).drift)
          (fun _ ↦ 1) 0 startValue) i)) ∧
    (∀ i : Fin 2, ∃ e : Scale, G.μ.real (arrival false e G hG deadline i) <
      G.μ.real (arrival false unitScale G hG deadline i)) ∧
    (G.μ.real (firstBy true unitScale G hG deadline 1) = 0 ∧
      ∀ i : Fin 2, 0 < G.μ.real (firstBy false unitScale G hG deadline i)) ∧
    (∀ joint e q, ∀ i, ∑ j, (mind joint e).amplitude q (.inr (.inl i)) j ^ 2 = e.val ^ 2) ∧
    (∀ joint e q, ∀ i k, ∑ j, (mind joint e).amplitude q (.inl (i,k)) j ^ 2 = e.val ^ 2) ∧
    (∀ joint e q, ∀ i b a, ∑ j,
      (mind joint e).amplitude q (.inr (.inr (.inl (i,b,a)))) j ^ 2 = e.val ^ 2) := by
  refine ⟨?_, two_scales G hG, ⟨joint_other_zero unitScale G hG deadline,
    independent_first_positive G hG⟩, ?_, ?_, ?_⟩
  · intro joint e
    exact ⟨admission joint e, complete_run joint e G hG,
      (shared_primitives joint e).1, (shared_primitives joint e).2.1,
      global_start joint e G hG, entering_target joint e⟩
  · intro joint e q
    exact (loading_sizes joint e q).1
  · intro joint e q
    exact (loading_sizes joint e q).2.1
  · intro joint e q
    exact (loading_sizes joint e q).2.2

end
end MindFormal.A699Shared.SameSupport

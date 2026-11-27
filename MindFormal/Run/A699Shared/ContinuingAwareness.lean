import MindFormal.Run.A699Shared.NormActivity
import MindFormal.Tools.A699Shared.ContinuingPassage
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Takes a complete native experiment with zero-only activity reflection
and a fixed positive norm of one activity's original finite loading row.
Provides almost surely arbitrarily late raw awareness, hence eventual raw
awareness, at every prescribed finite level. The loading direction may
depend on the complete state. All II/III/D4 dynamics, IV/V clocks, returns
and source dependencies continue. Sol instantiates the printed norm and
floor hypotheses; no target envelope, recurrence or passage probability is
supplied. No mean-wait asymptotics or overt-act claim is made here. -/
theorem native_continuing_awareness (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (α : ℝ) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0, s ≤ t ∧ α < activity E.observed a t ω i := by
  obtain ⟨W, hW, hm, hc, _, he⟩ := exists_native_norm_activity E a i hχ hn hlo hup
  exact ae_continuing_upcross hW hm hc
    ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩ hχ α
    (fun t ω ↦ activity E.observed a t ω i) (fun t ω ↦ target E.observed a t ω i)
    (fun ω ↦ activity_continuous E.observed a ω i) he
    (.of_forall fun ω t ↦
      (assembledTarget_bounds (E.observed.member a).drift (E.observed.input t ω a)
        (E.observed.rawMode t ω a) (E.observed.path a t ω) i).1)

/-- The same event covers every content of the finite native group.
This says each coordinate has later visits; it does not assert a simultaneous
quorum, independence of activities, or permanent maintenance. -/
theorem all_native_continuing_awareness
    (χ : (a : A) → Fin (N a) → ℝ) (hχ : ∀ a i, 0 < χ a i)
    (hn : ∀ a i, ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ a i ^ 2)
    (hlo : ∀ a i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ a i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (α : (a : A) → Fin (N a) → ℝ) :
    ∀ᵐ ω ∂μ, ∀ a i, ∀ s : ℝ≥0, ∃ t : ℝ≥0,
      s ≤ t ∧ α a i < activity E.observed a t ω i := by
  exact ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    native_continuing_awareness E a i (hχ a i) (hn a i) (hlo a i) (hup a i) (α a i)

end
end MindFormal.A699Shared

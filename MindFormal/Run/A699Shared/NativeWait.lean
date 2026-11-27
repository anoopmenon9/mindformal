import MindFormal.Run.A699Shared.ContinuingAwareness
import MindFormal.Tools.A699Shared.WaitMean
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The explicit failure probability for a unit-interval forcing trial.
It is uniform in the native entering state and the complete target path. -/
def nativeWaitFailure (a : A) (χ α : ℝ) : ℝ≥0∞ :=
  (gaussianReal 0 1) (Iic (α * (1 + (E.observed.member a).activity.ν) / χ))

/-- Takes the printed constant positive activity-noise norm on the actual
finite original source bank and the physical zero-only floor. Provides an
explicit geometric bound for the actual first raw-awareness time, retaining
all continuing writers, clocks, pool and world dependencies. No global
state box or target enclosure is required. -/
theorem native_wait_geometric (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (α : ℝ) (k : ℕ) :
    μ {ω | ((k : ℝ≥0) : WithTop ℝ≥0) <
      levelHit (fun t ω ↦ activity E.observed a t ω i) α ω} ≤
      nativeWaitFailure E a χ α ^ k := by
  obtain ⟨W, hW, _, hc, _, he⟩ := exists_native_norm_activity E a i hχ hn hlo hup
  exact scalar_wait_geometric hW hc
    ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩ hχ α
    (fun t ω ↦ activity E.observed a t ω i) (fun t ω ↦ target E.observed a t ω i)
    (fun ω ↦ activity_continuous E.observed a ω i) he
    (.of_forall fun ω t ↦
      (assembledTarget_bounds (E.observed.member a).drift (E.observed.input t ω a)
        (E.observed.rawMode t ω a) (E.observed.path a t ω) i).1) k

/-- A finite mean for the complete native raw-awareness time, including
the initially-aware and zero-threshold cases. The geometric forcing bound
is deliberately separate from the sharp held-target SI6/SI7 asymptotics.
Sol may use this estimate to justify limits of stopped expectations; mean
finiteness is proved here rather than assumed in an optional-stop argument. -/
theorem native_wait_mean (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (α : ℝ) :
    let τ : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity E.observed a t ω i) α
    (∫⁻ ω, τ ω ∂μ) ≤ (1 - nativeWaitFailure E a χ α)⁻¹ ∧
      (∫⁻ ω, τ ω ∂μ) < ∞ := by
  let τ : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity E.observed a t ω i) α
  have hτ := isStoppingTime_levelHit (activity_adapted E.observed a i)
    (fun ω ↦ activity_continuous E.observed a ω i) α
  apply mean_le_of_geometric_tail τ
  · intro k
    exact (ℱ.le k) _ (hτ.measurableSet_gt (k : ℝ≥0))
  · exact unit_failure_lt_one _
  · exact native_wait_geometric E a i hχ hn hlo hup α

end
end MindFormal.A699Shared

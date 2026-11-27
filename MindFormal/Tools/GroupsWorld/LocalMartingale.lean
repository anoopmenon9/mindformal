import MindFormal.Tools.GroupsWorld.RowLinearity
set_option linter.style.header false

/-! A pasted, locally square-integrable process has stopped martingales.
There is no unstopped true-martingale or moment conclusion. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- The usual local-martingale property, expressed by increasing stopping
times escaping every finite horizon almost surely. -/
def IsLocalMartingale (M : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0,
    (∀ n, IsStoppingTime ℱ (τ n)) ∧
    (∀ ω, Monotone fun n ↦ τ n ω) ∧
    (∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) < τ n ω) ∧
    (∀ n, Martingale (stoppedProcess M (τ n)) ℱ μ)

/-- Pasting compatible localized martingales proves precisely the local
property, including actual stopped-process identification. -/
theorem exists_localMartingale_pasting
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → WithTop ℝ≥0)
    (hτ : ∀ n, IsStoppingTime ℱ (τ n))
    (hmono : ∀ ω, Monotone fun n ↦ τ n ω)
    (hM : ∀ n, Martingale (M n) ℱ μ)
    (hc : ∀ n, ∀ᵐ ω ∂μ, Continuous fun t ↦ M n t ω)
    (hcover : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) < τ n ω)
    (hcons : ∀ n m, n ≤ m → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ τ n ω → M n t ω = M m t ω)
    (hfreeze : ∀ n, ∀ᵐ ω ∂μ, ∀ t,
      stoppedProcess (M n) (τ n) t ω = M n t ω) :
    ∃ X : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ X ∧
      (∀ ω, Continuous fun t ↦ X t ω) ∧ IsLocalMartingale X ℱ μ ∧
      (∀ᵐ ω ∂μ, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ n ω → X t ω = M n t ω) := by
  obtain ⟨X, hXa, hXc, hXeq⟩ := exists_continuous_pasting hnull M τ
    (fun n ↦ (hM n).stronglyAdapted) hc hcover hcons
  refine ⟨X, hXa, hXc, ⟨τ, hτ, hmono, hcover, ?_⟩, hXeq⟩
  intro n
  refine (hM n).congr (hXa.stoppedProcess hXc (hτ n)) fun t ↦ ?_
  filter_upwards [hXeq, hfreeze n] with ω hω hf
  let r : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ n ω)).untopA
  have hr : (r : WithTop ℝ≥0) ≤ τ n ω := by
    generalize hval : τ n ω = z
    cases z using WithTop.recTopCoe with
    | top => exact le_top
    | coe u =>
      change ((min (t : WithTop ℝ≥0) (τ n ω)).untopA : WithTop ℝ≥0) ≤ u
      rw [hval, ← WithTop.coe_min]
      exact WithTop.coe_le_coe.mpr (min_le_right t u)
  calc
    M n t ω = M n r ω := (hf t).symm
    _ = X r ω := (hω n r hr).symm
    _ = stoppedProcess X (τ n) t ω := rfl

end
end MindFormal.GroupsWorld

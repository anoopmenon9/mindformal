import MindFormal.Run.ResidualClockSplice
import MindFormal.Run.NativeLocality
set_option linter.style.header false

/-! Continuing native clocks with an arbitrary retained entering release.
The installed clock splice is reused after preserving its threshold tests. -/
namespace MindFormal.A617Settling
noncomputable section
open Set RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem remainingRelease_le_iff {N : ℕ} (c ρ : ℝ) (enter : ℝ≥0)
    (past : FiniteActionHistory (Fin N)) {u : ℝ} (hu : 0 ≤ u) :
    (remainingRelease c ρ enter past : ℝ) ≤ u ↔
      (enter : ℝ) ≤ c + u ∧ release ρ past ≤ c + u := by
  simp only [remainingRelease, Real.coe_toNNReal', max_le_iff]
  constructor
  · rintro ⟨h, _⟩
    constructor <;> linarith [le_max_left (enter : ℝ) (release ρ past),
      le_max_right (enter : ℝ) (release ρ past)]
  · rintro ⟨he, hr⟩
    exact ⟨by linarith [max_le he hr], hu⟩

def gatedFuture {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (enter : ℝ≥0) (S : NativeSchedule (residualGuard enter g) f H ρ)
    (c : ℝ) (hc : c ≤ H)
    (hg : ∀ i, Continuous (fun t ↦ g t i)) :=
  nativeScheduleOfPaths
    (residualGuard (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
      (fun t ↦ residualGuard enter g (c + t)))
    (fun t ↦ f (c + t)) (H - c) ρ S.positive_pause
    (fun i ↦ by unfold residualGuard; fun_prop)

theorem gatedFuture_history {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (enter : ℝ≥0) (S : NativeSchedule (residualGuard enter g) f H ρ)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, Continuous (fun t ↦ g t i))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ enter (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    nativeActionHistory F = nativeActionHistory (gatedFuture enter S c hc hg) := by
  apply native_history_order_eq
  · intro u hu i
    rw [residualGuard_qualifies, residualGuard_qualifies, residualGuard_qualifies,
      remainingRelease_le_iff _ _ _ _ hu.1,
      remainingRelease_le_iff _ _ _ _ hu.1]
    change (0 ≤ c + u ∧ _ ) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨_, hr⟩, he, hq⟩
      exact ⟨⟨he, hr⟩, hq⟩
    · rintro ⟨⟨he, hr⟩, hq⟩
      exact ⟨⟨add_nonneg hc0 hu.1, hr⟩, he, hq⟩
  · intro u hu i j
    rfl
  · rfl

theorem residual_future_join {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (enter : ℝ≥0) (S : NativeSchedule (residualGuard enter g) f H ρ)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, Continuous (fun t ↦ g t i))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ enter (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    joinHistory c (nativeActionHistory (S.closedPrefix c hc)) (nativeActionHistory F) =
      nativeActionHistory S := by
  rw [gatedFuture_history enter S c hc0 hc hg F]
  exact native_joinHistory S c hc0 hc
    (fun i ↦ by unfold residualGuard; fun_prop)
    (gatedFuture enter S c hc hg)

end
end MindFormal.A617Settling

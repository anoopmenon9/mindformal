import MindFormal.Run.A617Settling.ResidualRemainders
set_option linter.style.header false

/-! Pointwise continuation of the original half-open pulse, including an unfinished old pulse. -/
namespace MindFormal.A617Settling
noncomputable section
open Set RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem lt_clipped_sub {c t d : ℝ} (ht : 0 ≤ t) :
    t < ((d - c).toNNReal : ℝ) ↔ c + t < d := by
  rw [Real.coe_toNNReal', lt_max_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    exact Or.inl (by linarith)

theorem pulse_indicator_max (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∨ q then (1 : ℝ) else 0) = max (if p then 1 else 0) (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem residual_future_pulse {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (releaseEnter : ℝ≥0) (pulseEnter : Fin N → ℝ≥0)
    (S : NativeSchedule (residualGuard releaseEnter g) f H ρ)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, Continuous (fun t ↦ g t i))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ releaseEnter
        (nativeActionHistory (S.closedPrefix c hc))) (fun t ↦ g (c + t)))
      (fun t ↦ f (c + t)) (H - c) ρ)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    residualPulse pulseEnter ρ (nativeActionHistory S) (c + t) i =
      residualPulse
        (remainingPulse c ρ pulseEnter (nativeActionHistory (S.closedPrefix c hc)))
        ρ (nativeActionHistory F) t i := by
  rw [gatedFuture_history releaseEnter S c hc0 hc hg F]
  let F₀ := gatedFuture releaseEnter S c hc hg
  have hs := future_pulse S c hc0 hc
    (fun i ↦ by unfold residualGuard; fun_prop) F₀ t ht i
  unfold residualPulse
  rw [hs, remainingPulse_split c ρ hc0, NNReal.coe_max]
  simp only [lt_max_iff, lt_clipped_sub ht, pulse_indicator_max, residualPulse]
  exact (max_assoc _ _ _).symm

end
end MindFormal.A617Settling

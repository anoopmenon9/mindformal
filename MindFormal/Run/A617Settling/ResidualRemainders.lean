import MindFormal.Run.A617Settling.ResidualClockContinuation
set_option linter.style.header false

/-! The entering durations survive native splicing through their exact residual maxima. -/
namespace MindFormal.A617Settling
noncomputable section
open Set RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem clipped_max (a b : ℝ) :
    (max a b).toNNReal = max a.toNNReal b.toNNReal := by
  apply NNReal.eq
  simp only [Real.coe_toNNReal', NNReal.coe_max]
  simp [max_assoc, max_left_comm]

theorem clipped_sub_clipped (a b : ℝ) (hb : 0 ≤ b) :
    ((a.toNNReal : ℝ) - b).toNNReal = (a - b).toNNReal := by
  by_cases ha : 0 ≤ a
  · rw [Real.coe_toNNReal _ ha]
  · have ha' : a ≤ 0 := (lt_of_not_ge ha).le
    rw [Real.toNNReal_of_nonpos ha', NNReal.coe_zero,
      Real.toNNReal_of_nonpos (by linarith : 0 - b ≤ 0),
      Real.toNNReal_of_nonpos (by linarith : a - b ≤ 0)]

theorem remainingRelease_split {N : ℕ} (H ρ : ℝ) (hH : 0 ≤ H) (enter : ℝ≥0)
    (h : FiniteActionHistory (Fin N)) :
    remainingRelease H ρ enter h =
      max ((enter : ℝ) - H).toNNReal (remainingRelease H ρ 0 h) := by
  unfold remainingRelease
  rw [← max_sub_sub_right, clipped_max, ← max_sub_sub_right, clipped_max]
  simp only [NNReal.coe_zero, zero_sub,
    Real.toNNReal_of_nonpos (neg_nonpos.mpr hH), zero_max]

theorem remainingPulse_split {N : ℕ} (H ρ : ℝ) (hH : 0 ≤ H) (enter : Fin N → ℝ≥0)
    (h : FiniteActionHistory (Fin N)) (i : Fin N) :
    remainingPulse H ρ enter h i =
      max ((enter i : ℝ) - H).toNNReal (remainingPulse H ρ 0 h i) := by
  simp only [remainingPulse, Pi.zero_apply, NNReal.coe_zero, zero_sub,
    Real.toNNReal_of_nonpos (neg_nonpos.mpr hH), zero_max]

theorem remainingRelease_residual_splice {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (enter : ℝ≥0) (S : NativeSchedule (residualGuard enter g) f H ρ)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, Continuous (fun t ↦ g t i))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ enter (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    remainingRelease H ρ enter (nativeActionHistory S) =
      remainingRelease (H - c) ρ
        (remainingRelease c ρ enter (nativeActionHistory (S.closedPrefix c hc)))
          (nativeActionHistory F) := by
  rw [gatedFuture_history enter S c hc0 hc hg F]
  let F₀ := gatedFuture enter S c hc hg
  have hs := remainingRelease_splice S c hc0 hc
    (fun i ↦ by unfold residualGuard; fun_prop) F₀
  rw [remainingRelease_split H ρ (hc0.trans hc) enter,
    remainingRelease_split (H - c) ρ (sub_nonneg.mpr hc),
    remainingRelease_split c ρ hc0 enter, NNReal.coe_max,
    ← max_sub_sub_right, clipped_max,
    clipped_sub_clipped _ _ (sub_nonneg.mpr hc)]
  rw [show (enter : ℝ) - c - (H - c) = (enter : ℝ) - H by ring]
  rw [remainingRelease_split (H - c) ρ (sub_nonneg.mpr hc)] at hs
  rw [max_assoc, ← hs]

theorem remainingPulse_residual_splice {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (releaseEnter : ℝ≥0) (pulseEnter : Fin N → ℝ≥0)
    (S : NativeSchedule (residualGuard releaseEnter g) f H ρ)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, Continuous (fun t ↦ g t i))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ releaseEnter
        (nativeActionHistory (S.closedPrefix c hc))) (fun t ↦ g (c + t)))
      (fun t ↦ f (c + t)) (H - c) ρ) :
    remainingPulse H ρ pulseEnter (nativeActionHistory S) =
      remainingPulse (H - c) ρ
        (remainingPulse c ρ pulseEnter (nativeActionHistory (S.closedPrefix c hc)))
          (nativeActionHistory F) := by
  rw [gatedFuture_history releaseEnter S c hc0 hc hg F]
  let F₀ := gatedFuture releaseEnter S c hc hg
  have hs := remainingPulse_splice S c hc0 hc
    (fun i ↦ by unfold residualGuard; fun_prop) F₀
  funext i
  have hs' := congrFun hs i
  rw [remainingPulse_split H ρ (hc0.trans hc),
    remainingPulse_split (H - c) ρ (sub_nonneg.mpr hc),
    remainingPulse_split c ρ hc0, NNReal.coe_max,
    ← max_sub_sub_right, clipped_max,
    clipped_sub_clipped _ _ (sub_nonneg.mpr hc)]
  rw [show (pulseEnter i : ℝ) - c - (H - c) = (pulseEnter i : ℝ) - H by ring]
  rw [remainingPulse_split (H - c) ρ (sub_nonneg.mpr hc)] at hs'
  rw [max_assoc, ← hs']

end
end MindFormal.A617Settling

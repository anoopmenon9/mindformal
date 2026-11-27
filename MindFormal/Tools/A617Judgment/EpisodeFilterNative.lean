import MindFormal.Tools.A617Judgment.EpisodeObservableLeft
import MindFormal.Tools.A617Judgment.EpisodeCompensation
set_option linter.style.header false

/-! On the certified horizon, the stopped measurable construction agrees
with the original chronological world and its zero-start filters. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory Set
variable {I : Type*}

theorem baselineX_congr (ν A : ℝ) (w v : ℝ → I) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, w s = v s) (i : I) : baselineX ν A w i t = baselineX ν A v i t := by
  unfold baselineX expConv
  congr 2
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [uIcc_of_le ht] at hs
  by_cases hi : v s = i <;> simp [portSignal,h s hs,hi]

theorem baselineR_congr (ν rate A : ℝ) (w v : ℝ → I) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, w s = v s) (i : I) :
    baselineR ν rate A w i t = baselineR ν rate A v i t := by
  unfold baselineR expConv
  congr 2
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [uIcc_of_le ht] at hs
  rw [baselineX_congr ν A w v hs.1 (fun u hu ↦ h u ⟨hu.1,hu.2.trans hs.2⟩) i]

namespace Clock

theorem stoppedWorld_eq_world (K : ℕ) (H : ℝ) (initial : I)
    (ω : Space (I → I)) (hω : Simple ω) {t : ℝ} (ht : t ≤ H) :
    stoppedWorld K H initial t ω = world ω K initial t := by
  classical
  simp only [stoppedWorld,ite_eq_left hω,world]
  exact FiniteJumps.through_filter initial (schedule ω K) ht

theorem leftWorld_eq_before (K : ℕ) (H : ℝ) (initial : I)
    (ω : Space (I → I)) (hω : Simple ω) {t : ℝ} (ht : t ≤ H) :
    leftWorld K H initial t ω = FiniteJumps.before initial (schedule ω K) t := by
  classical
  simp only [leftWorld,ite_eq_left hω]
  exact FiniteJumps.before_filter initial (schedule ω K) ht

theorem filterX_native (ν A : ℝ) (K : ℕ) (H : ℝ) (initial i : I)
    (ω : Space (I → I)) (hω : Simple ω) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    filterX ν A K H initial i ω t = baselineX ν A (world ω K initial) i t := by
  rw [filterX_eq ν A K H initial i ω ht0]
  exact baselineX_congr ν A _ _ ht0
    (fun s hs ↦ stoppedWorld_eq_world K H initial ω hω (hs.2.trans htH)) i

theorem filterR_native (ν rate A : ℝ) (K : ℕ) (H : ℝ) (initial i : I)
    (ω : Space (I → I)) (hω : Simple ω) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    filterR ν rate A K H initial i ω t = baselineR ν rate A (world ω K initial) i t := by
  rw [filterR_eq,max_eq_left ht0]
  exact baselineR_congr ν rate A _ _ ht0
    (fun s hs ↦ stoppedWorld_eq_world K H initial ω hω (hs.2.trans htH)) i

variable [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem leftJumpObservable_native (p : Quadratic I) (ν rate A : ℝ)
    (K : ℕ) (H : ℝ) (initial : I) (ω : Space (I → I)) (hω : Simple ω)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) (mark : I → I) :
    leftJumpObservable p ν rate A K H initial mark ω t =
      Quadratic.markJump p ν rate A (world ω K initial)
        (FiniteJumps.before initial (schedule ω K) t) t mark := by
  unfold leftJumpObservable leftObservable Quadratic.markJump Quadratic.path
  simp only [leftWorld_eq_before K H initial ω hω htH,
    filterX_native ν A K H initial _ ω hω ht0 htH,
    filterR_native ν rate A K H initial _ ω hω ht0 htH,id_eq]

end Clock
end
end MindFormal.A617Judgment.Episodes

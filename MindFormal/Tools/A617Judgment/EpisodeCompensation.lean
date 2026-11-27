import MindFormal.Tools.A617Judgment.EpisodeCorrectorPath
import MindFormal.Tools.A617Judgment.EpisodeMarks
set_option linter.style.header false

/-! The pathwise Dynkin process equals the actual marked jump sum minus
its generator compensation. The mark average is computed from the finite
transition rows. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]

namespace Quadratic

theorem clock_dynkin (G : Generator I) (p : Quadratic I) (ν rate A : ℝ)
    (ω : Clock.Space (I → I)) (hω : Clock.Simple ω) (K : ℕ) (initial : I)
    {H : ℝ} (hH : 0 ≤ H) :
    dynkin p G ν rate A (Clock.world ω K initial) initial H =
      FiniteJumps.jumpSum (path p ν rate A (Clock.world ω K initial)) initial
        ((Clock.schedule ω K).filter fun e ↦ e.1 ≤ H) -
      ∫ t in 0..H, ∑ j, G.Q (Clock.world ω K initial t) j *
        path p ν rate A (Clock.world ω K initial) j t := by
  let w := Clock.world ω K initial
  have hm (i : I) : MeasurableSet {t | w t = i} :=
    (Clock.world_measurable ω K initial) (measurableSet_singleton i)
  have hg : IntervalIntegrable
      (fun t ↦ path (generator G ν rate A p) ν rate A w (w t) t) volume 0 H :=
    FiniteJumps.through_intervalIntegrable _ initial (Clock.schedule ω K)
      (fun i ↦ (path_ac _ ν rate A w hH hm i).continuousOn.intervalIntegrable)
  have hv : IntervalIntegrable (fun t ↦ velocity p ν rate A w (w t) t) volume 0 H :=
    FiniteJumps.through_intervalIntegrable _ initial (Clock.schedule ω K)
      (velocity_integrable p ν rate A w hH hm)
  have hq : IntervalIntegrable (fun t ↦ ∑ j, G.Q (w t) j * path p ν rate A w j t)
      volume 0 H := by
    apply (hg.sub hv).congr
    intro t _
    change path (generator G ν rate A p) ν rate A w (w t) t-
      velocity p ν rate A w (w t) t = _
    linarith [generator_path G p ν rate A w t]
  have he : (∫ t in 0..H, path (generator G ν rate A p) ν rate A w (w t) t) =
      (∫ t in 0..H, ∑ j, G.Q (w t) j * path p ν rate A w j t) +
      ∫ t in 0..H, velocity p ν rate A w (w t) t := by
    rw [← intervalIntegral.integral_add hq hv]
    exact intervalIntegral.integral_congr (fun t _ ↦ generator_path G p ν rate A w t)
  have hp := clock_polynomial_path p ν rate A ω hω K initial hH
  change path p ν rate A w (w H) H-path p ν rate A w initial 0 = _ at hp
  unfold dynkin
  change path p ν rate A w (w H) H-path p ν rate A w initial 0-
    (∫ t in 0..H, path (generator G ν rate A p) ν rate A w (w t) t) = _
  rw [he]
  linarith


def markJump (p : Quadratic I) (ν rate A : ℝ) (world : ℝ → I)
    (s : I) (t : ℝ) (mark : I → I) : ℝ :=
  path p ν rate A world (mark s) t - path p ν rate A world s t

theorem markJump_average (G : Generator I) (q : ℝ) (hq : 0 < q)
    (hcap : ∀ i, -q ≤ G.Q i i) (p : Quadratic I) (ν rate A : ℝ)
    (world : ℝ → I) (s : I) (t : ℝ) :
    q*(∫ mark, markJump p ν rate A world s t mark ∂G.markLaw q hq hcap) =
      ∑ j, G.Q s j * path p ν rate A world j t := by
  unfold markJump
  rw [integral_sub (Integrable.of_finite) (integrable_const _)]
  have hc : (∫ _mark : I → I, path p ν rate A world s t ∂G.markLaw q hq hcap) =
      path p ν rate A world s t := by simp
  rw [hc]
  exact G.mark_generator q hq hcap (fun j ↦ path p ν rate A world j t) s

/-- Compensation uses the state just before the mark. Its replacement in
the time integral is justified by the finite set of actual jump times. -/
theorem clock_compensation (G : Generator I) (q : ℝ) (hq : 0 < q)
    (hcap : ∀ i, -q ≤ G.Q i i) (p : Quadratic I) (ν rate A : ℝ)
    (ω : Clock.Space (I → I)) (hω : Clock.Simple ω) (K : ℕ) (initial : I)
    {H : ℝ} (hH : 0 ≤ H) :
    dynkin p G ν rate A (Clock.world ω K initial) initial H =
      FiniteJumps.jumpSum (path p ν rate A (Clock.world ω K initial)) initial
        ((Clock.schedule ω K).filter fun e ↦ e.1 ≤ H) -
      q*(∫ t in 0..H, ∫ mark, markJump p ν rate A (Clock.world ω K initial)
        (FiniteJumps.before initial (Clock.schedule ω K) t) t mark ∂G.markLaw q hq hcap) := by
  rw [clock_dynkin G p ν rate A ω hω K initial hH]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [FiniteJumps.through_ae_eq_before initial (Clock.schedule ω K)] with t ht _
  change ∑ j, G.Q (FiniteJumps.through initial (Clock.schedule ω K) t) j *
    path p ν rate A (Clock.world ω K initial) j t = _
  rw [ht]
  exact (markJump_average G q hq hcap p ν rate A (Clock.world ω K initial) _ t).symm

end Quadratic
end
end MindFormal.A617Judgment.Episodes

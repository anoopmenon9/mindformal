import MindFormal.Tools.A617Judgment.EpisodeJumpSum
import MindFormal.Tools.A617Judgment.EpisodeSchedule
import MindFormal.Tools.A617Judgment.EpisodeBaseline
set_option linter.style.header false

/-! The source polynomial evaluated on the constructed episode world and
its zero-start filters satisfies an exact pathwise jump identity. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
variable {I : Type*} [Fintype I]

namespace Quadratic

def path (p : Quadratic I) (ν rate A : ℝ) (world : ℝ → I) (s : I) (t : ℝ) : ℝ :=
  eval p s (fun i ↦ baselineX ν A world i t) (fun i ↦ baselineR ν rate A world i t)

def velocity (p : Quadratic I) (ν rate A : ℝ) (world : ℝ → I) (s : I) (t : ℝ) : ℝ :=
  differential p s (fun i ↦ baselineX ν A world i t) (fun i ↦ baselineR ν rate A world i t)
    (fun i ↦ ν*(portSignal A world i t-baselineX ν A world i t))
    (fun i ↦ rate*(baselineX ν A world i t-baselineR ν rate A world i t))

theorem path_ac (p : Quadratic I) (ν rate A : ℝ) (world : ℝ → I) {H : ℝ} (hH : 0 ≤ H)
    (hm : ∀ i, MeasurableSet {t | world t = i}) (s : I) :
    AbsolutelyContinuousOnInterval (path p ν rate A world s) 0 H :=
  eval_path_ac p s _ _ (fun i ↦ (baselineX_integral hH world hm i).1)
    (fun i ↦ (baselineR_integral hH world hm i).1)

theorem path_derivative (p : Quadratic I) (ν rate A : ℝ) (world : ℝ → I)
    {H : ℝ} (hH : 0 ≤ H) (hm : ∀ i, MeasurableSet {t | world t = i}) (s : I) :
    ∀ᵐ t, t ∈ uIcc 0 H → HasDerivAt (path p ν rate A world s)
      (velocity p ν rate A world s t) t := by
  have hd := baseline_derivatives (ν := ν) (rate := rate) (A := A) hH world hm
  filter_upwards [hd.1,hd.2] with t hx hr ht
  exact eval_path_hasDerivAt p s _ _ _ _ t (hx ht) (hr ht)

theorem velocity_integrable (p : Quadratic I) (ν rate A : ℝ) (world : ℝ → I)
    {H : ℝ} (hH : 0 ≤ H) (hm : ∀ i, MeasurableSet {t | world t = i}) (s : I) :
    IntervalIntegrable (velocity p ν rate A world s) volume 0 H := by
  apply (path_ac p ν rate A world hH hm s).intervalIntegrable_deriv.congr_ae
  filter_upwards [ae_restrict_of_ae (path_derivative p ν rate A world hH hm s),
    ae_restrict_mem measurableSet_uIoc] with t ht hmem
  exact (ht (Set.uIoc_subset_uIcc hmem)).deriv

theorem path_integral (p : Quadratic I) (ν rate A : ℝ) (world : ℝ → I)
    {H a b : ℝ} (hH : 0 ≤ H) (hm : ∀ i, MeasurableSet {t | world t = i}) (s : I)
    (ha : a ∈ Icc 0 H) (hb : b ∈ Icc 0 H) :
    (∫ t in a..b, velocity p ν rate A world s t) =
      path p ν rate A world s b - path p ν rate A world s a := by
  have hsub : uIcc a b ⊆ uIcc 0 H := by
    rw [uIcc_of_le hH]
    exact uIcc_subset_Icc ha hb
  rw [← ((path_ac p ν rate A world hH hm s).mono hsub).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [path_derivative p ν rate A world hH hm s] with t ht hmem
  exact (ht (hsub (Set.uIoc_subset_uIcc hmem))).deriv.symm

end Quadratic

/-- The finite clock, actual world updates and zero-start filters give the
continuous-plus-jump formula. No martingale identity is a hypothesis. -/
theorem clock_polynomial_path [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Quadratic I) (ν rate A : ℝ) (ω : Clock.Space (I → I)) (hω : Clock.Simple ω)
    (K : ℕ) (initial : I) {H : ℝ} (hH : 0 ≤ H) :
    Quadratic.path p ν rate A (Clock.world ω K initial) (Clock.world ω K initial H) H -
      Quadratic.path p ν rate A (Clock.world ω K initial) initial 0 =
      (∫ t in 0..H, Quadratic.velocity p ν rate A (Clock.world ω K initial)
        (Clock.world ω K initial t) t) +
      FiniteJumps.jumpSum (Quadratic.path p ν rate A (Clock.world ω K initial)) initial
        ((Clock.schedule ω K).filter fun e ↦ e.1 ≤ H) := by
  let w := Clock.world ω K initial
  let es := (Clock.schedule ω K).filter fun e ↦ e.1 ≤ H
  have hm (i : I) : MeasurableSet {t | w t = i} :=
    (Clock.world_measurable ω K initial) (measurableSet_singleton i)
  have he : ∀ e ∈ es, e.1 ∈ Icc 0 H := by
    intro e he
    obtain ⟨hmem,hH'⟩ := List.mem_filter.1 he
    exact ⟨(Clock.schedule_positive ω hω K e hmem).le,of_decide_eq_true hH'⟩
  have ht := (Clock.schedule_strict ω hω K).filter (fun e ↦ e.1 ≤ H)
  have hh := FiniteJumps.chain_rule
    (Quadratic.path p ν rate A w) (Quadratic.velocity p ν rate A w)
    initial es hH ht he
    (Quadratic.velocity_integrable p ν rate A w hH hm)
    (fun i a b ha hb ↦ Quadratic.path_integral p ν rate A w hH hm i ha hb)
  have hend : FiniteJumps.evolve initial es = w H :=
    FiniteJumps.evolve_filter initial (Clock.schedule ω K) H
  rw [hend] at hh
  convert hh using 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [] with t ht
  rw [Set.uIoc_of_le hH] at ht
  rw [show FiniteJumps.through initial es t = w t from
    FiniteJumps.through_filter initial (Clock.schedule ω K) ht.2]

end
end MindFormal.A617Judgment.Episodes

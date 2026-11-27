import MindFormal.Tools.A617Judgment.EpisodeFiniteOccupation
set_option linter.style.header false

/-! Positivity of the computed stationary average is proved from the
constructed finite-horizon occupation event. No invariant law of the
continuous filter process is assumed. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology NNReal ENNReal BigOperators
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I] [Nonempty I]
namespace Quadratic

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [TopologicalSpace I] [DiscreteTopology I] [Nonempty I] in
theorem switching_path_integrable (p : Quadratic I) (ν rate A : ℝ)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i}) {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable (fun t ↦ path p ν rate A world (world t) t) volume 0 H := by
  classical
  have he : (fun t ↦ path p ν rate A world (world t) t) =
      fun t ↦ ∑ i, {s | world s = i}.indicator (path p ν rate A world i) t := by
    funext t
    simp [Set.indicator,eq_comm]
  rw [he]
  have hi (i : I) : IntervalIntegrable
      ({s | world s = i}.indicator (path p ν rate A world i)) volume 0 H := by
    have hh : IntervalIntegrable (path p ν rate A world i) volume 0 H :=
      (path_ac p ν rate A world hH hm i).continuousOn.intervalIntegrable
    exact ⟨hh.1.indicator (hm i),hh.2.indicator (hm i)⟩
  convert IntervalIntegrable.sum Finset.univ (fun i _ ↦ hi i) using 1
  funext t
  exact (Finset.sum_apply t Finset.univ _).symm

theorem average_nonneg_on_box (G : Generator I) (hir : G.Irreducible) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (h : Quadratic I)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i)
    (hpos : ∀ s x r, (∀ i, x i ∈ Icc 0 A) → (∀ i, r i ∈ Icc 0 A) → 0 ≤ eval h s x r) :
    0 ≤ average G d ν rate A h := by
  by_contra hc
  let a := -average G d ν rate A h
  have ha : 0 < a := neg_pos.mpr (not_le.mp hc)
  let B := bound (normalizedSolution G d ν rate A h) A
  have hB : 0 ≤ B := bound_nonneg _ hA
  obtain ⟨n,hn⟩ := exists_nat_gt (1+4*B/a+64*(q : ℝ)*B^2/a^2)
  have hn0 : (0 : ℝ) < n := by
    have hb : 0 ≤ 4*B/a := by positivity
    have hqB : 0 ≤ 64*(q : ℝ)*B^2/a^2 := by positivity
    linarith
  have hnB : 4*B/a < n := by
    have hh : 0 ≤ 64*(q : ℝ)*B^2/a^2 := by positivity
    linarith
  have hnq : 64*(q : ℝ)*B^2/a^2 < n := by
    have hh : 0 ≤ 4*B/a := by positivity
    linarith
  let z := a*(n : ℝ)/2
  have hz : 0 < z := by dsimp [z]; positivity
  have hsmall : 16*(q : ℝ)*B^2*(n : ℝ)/z^2 < 1 := by
    apply (div_lt_one (sq_pos_of_pos hz)).mpr
    have hh := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hnq
    have hh' := mul_lt_mul_of_pos_right hh hn0
    dsimp [z]
    nlinarith
  have hK : (n : ℝ) < (n+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
  obtain ⟨E,hE,hprob,hbound⟩ := occupation_event G hir d hd hds h hν hrate hA hn0
    (n+1) hK (Classical.arbitrary I) q hq hcap hz
  have hne : E.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty] at hprob
    change 1-min 1 (16*(q : ℝ)*B^2*(n : ℝ)/z^2) ≤ 0 at hprob
    rw [min_eq_right hsmall.le] at hprob
    linarith
  obtain ⟨ω,hω⟩ := hne
  let w := Clock.world ω (n+1) (Classical.arbitrary I)
  have hm (i : I) : MeasurableSet {s | w s = i} :=
    (Clock.world_measurable ω (n+1) (Classical.arbitrary I)) (measurableSet_singleton i)
  have hi := switching_path_integrable h ν rate A w hm hn0.le
  have hnonneg : 0 ≤ ∫ s in 0..(n : ℝ), path h ν rate A w (w s) s := by
    apply intervalIntegral.integral_nonneg hn0.le
    intro t ht
    apply hpos
    · intro i
      exact baselineX_bounds hν hA ht.1 w hm i
    · intro i
      exact baselineR_bounds hν hrate hA ht.1 w hm i
  have hb := (hbound ω hω).2 (n : ℝ) ⟨hn0.le,le_rfl⟩
  change |∫ s in 0..(n : ℝ), path h ν rate A w (w s) s-average G d ν rate A h| ≤ 2*B+z at hb
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const] at hb
  simp only [sub_zero,smul_eq_mul] at hb
  have he := le_trans (le_abs_self _) hb
  have hB' := (div_lt_iff₀ ha).mp hnB
  change _ ≤ 2*B+z at he
  dsimp [z,a] at he hB'
  nlinarith

end Quadratic
end
end MindFormal.A617Judgment.Episodes

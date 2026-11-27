import MindFormal.Tools.GroupsWorld.BrownianBlockCross
set_option linter.style.header false

/-! Finite elementary blocks may use different, repeated or shared original
sources and overlapping intervals. Their cross-variation retains all of these
correlations. This is a density lemma, not a finite-source scope restriction. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open StochasticCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem finite_sum_covariation
    {K L : Type*}
    (S : Finset K) (U : Finset L) (X : K → ℝ≥0 → Ω → ℝ)
    (Y : L → ℝ≥0 → Ω → ℝ) (q : K → L → Ω → ℝ) (t : ℝ≥0)
    (hX : ∀ i ∈ S, ∀ r, AEStronglyMeasurable (X i r) μ)
    (hY : ∀ j ∈ U, ∀ r, AEStronglyMeasurable (Y j r) μ)
    (hCov : ∀ i ∈ S, ∀ j ∈ U, TendstoInMeasure μ
      (fun n ↦ quadraticCovariationApprox (X i) (Y j) t (n + 1)) atTop (q i j)) :
    TendstoInMeasure μ (fun n ↦ quadraticCovariationApprox
      (fun r ω ↦ ∑ i ∈ S, X i r ω) (fun r ω ↦ ∑ j ∈ U, Y j r ω) t (n + 1))
        atTop (fun ω ↦ ∑ i ∈ S, ∑ j ∈ U, q i j ω) := by
  classical
  have hsumX (r) : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ S, X i r ω) μ := by
    convert Finset.aestronglyMeasurable_sum S (fun i hi ↦ hX i hi r) using 1
    funext ω
    rw [Finset.sum_apply]
  have hleft (j) (hj : j ∈ U) : TendstoInMeasure μ
      (fun n ↦ quadraticCovariationApprox (fun r ω ↦ ∑ i ∈ S, X i r ω)
        (Y j) t (n + 1)) atTop (fun ω ↦ ∑ i ∈ S, q i j ω) := by
    have hswap (i) (hi : i ∈ S) : TendstoInMeasure μ
        (fun n ↦ quadraticCovariationApprox (Y j) (X i) t (n + 1)) atTop (q i j) := by
      apply (hCov i hi j hj).congr_left
      intro n
      exact .of_forall fun ω ↦ quadraticCovariationApprox_comm _ _ _ _ ω
    have hsum := tendstoInMeasure_quadraticCovariationApprox_finset_sum
      S (Y j) X (fun _ ↦ 1) (fun i ↦ q i j) t (hY j hj) hX hswap
    simp only [one_mul] at hsum
    apply hsum.congr_left
    intro n
    exact .of_forall fun ω ↦ quadraticCovariationApprox_comm _ _ _ _ ω
  have htotal := tendstoInMeasure_quadraticCovariationApprox_finset_sum
    U (fun r ω ↦ ∑ i ∈ S, X i r ω) Y (fun _ ↦ 1)
      (fun j ω ↦ ∑ i ∈ S, q i j ω) t hsumX hY hleft
  simp only [one_mul] at htotal
  apply htotal.congr_right
  exact .of_forall fun ω ↦ Finset.sum_comm

omit [IsFiniteMeasure μ] in
theorem finite_source_blocks_variation [IsProbabilityMeasure μ]
    {J K : Type*} [DecidableEq J]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (S : Finset K) (j : K → J)
    (a b : K → ℝ≥0) (c : K → Ω → ℝ)
    (hc : ∀ i ∈ S, AEStronglyMeasurable (c i) μ) (t : ℝ≥0) :
    HasQuadraticVariationInProbabilityAt
      (fun r ω ↦ ∑ i ∈ S, c i ω * (B (j i) (min r (b i)) ω - B (j i) (min r (a i)) ω))
      μ t (fun ω ↦ ∑ i ∈ S, ∑ k ∈ S, c i ω * c k ω *
        (if j i = j k then clippedIntervalCross (a i) (b i) (a k) (b k) t else 0)) := by
  classical
  let X : K → ℝ≥0 → Ω → ℝ := fun i r ω ↦
    c i ω * (B (j i) (min r (b i)) ω - B (j i) (min r (a i)) ω)
  have hm (i) (hi : i ∈ S) (r) : AEStronglyMeasurable (X i r) μ :=
    (hc i hi).mul (((hB.measurable (j i) _).sub (hB.measurable (j i) _)).aestronglyMeasurable)
  have hp (i) (hi : i ∈ S) (k) (hk : k ∈ S) :=
    random_source_interval_covariation hB (j i) (j k) (a i) (b i) (a k) (b k) t
      (c i) (c k) (hc i hi) (hc k hk)
  have h := finite_sum_covariation S S X X _ t hm hm hp
  unfold HasQuadraticVariationInProbabilityAt
  apply h.congr_left
  intro n
  filter_upwards with ω
  simp only [quadraticCovariationApprox, quadraticVariationApprox, X, pow_two]

end
end MindFormal.GroupsWorld

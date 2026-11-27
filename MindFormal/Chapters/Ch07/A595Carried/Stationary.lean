import MindFormal.Tools.A595Carried.StationaryAffine
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : ℕ} {Λ : Type*} [Fintype Λ]

/-- 12.24.6. P: a stationary joint activity/D4-trace ensemble at each
positive rate, finite second moments, nonnegative linear presence weights,
constant positive gain, grounded beta and positive finite mean activities.
The fixed row forcing d is arbitrary; this includes exactly the finite
drive-presence coefficient moments in RC6.4. H: StationaryTrace contains
the joint laws and actual D4 derivatives, not their moment identities or
positivity. Coefficient moments are fixed independently of candidate links.
C: a unique full row configuration, explicit matrix-exponential affine
solutions from every start, and convergence of every affine solution to
that configuration. No reciprocal moment condition is imposed. This is
the stationary affine comparison. Applying it to actual conditional means
still requires those fixed conditional coefficient moments and justified
zero innovation means, as stated in the source. No stationary-input
factorization or equality with a noisy trajectory is inferred. Steps: none. -/
@[clause "12.24" 6]
theorem result_12_24_6_L598 (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (hβ1 : β < 1)
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i) (d : Fin N → EuclideanSpace ℝ (Fin N)) :
    ∃ center : Fin N → EuclideanSpace ℝ (Fin N),
      (∀ i, stationaryLoss S γ M β (a i) (center i) = d i) ∧
      (∀ other, (∀ i, stationaryLoss S γ M β (a i) (other i) = d i) → other = center) ∧
      (∀ start : Fin N → EuclideanSpace ℝ (Fin N),
        (∀ i, affineFlow (stationaryLoss S γ M β (a i)) (center i) (start i) 0 = start i) ∧
        (∀ t i, HasDerivAt (affineFlow (stationaryLoss S γ M β (a i)) (center i) (start i))
          (d i-stationaryLoss S γ M β (a i)
            (affineFlow (stationaryLoss S γ M β (a i)) (center i) (start i) t)) t) ∧
        Tendsto (fun t i ↦ affineFlow (stationaryLoss S γ M β (a i)) (center i) (start i) t)
          atTop (𝓝 center)) ∧
      (∀ W : ℝ → Fin N → EuclideanSpace ℝ (Fin N),
        (∀ t i, HasDerivAt (fun s ↦ W s i) (d i-stationaryLoss S γ M β (a i) (W t i)) t) →
        Tendsto W atTop (𝓝 center)) := by
  classical
  have hL i := stationaryLoss_coercive S γ hγ hM hβ hβ1 (ha i)
  have hc i : 0 < M*β*a i := mul_pos (mul_pos hM hβ) (ha i)
  have hex i := coercive_unique_center (stationaryLoss S γ M β (a i)) (hc i) (hL i) (d i)
  choose center he hu using hex
  refine ⟨center,he,?_,?_,?_⟩
  · intro other ho
    exact funext fun i ↦ hu i (other i) (ho i)
  · intro start
    refine ⟨fun i ↦ affineFlow_initial _ _ _,fun t i ↦ affineFlow_derivative _ _ _ _ (he i) t,?_⟩
    exact tendsto_pi_nhds.mpr fun i ↦ affine_converges _ (hc i) (hL i) _ _ (he i) _
      (affineFlow_derivative _ _ _ _ (he i))
  · intro W hW
    exact tendsto_pi_nhds.mpr fun i ↦ affine_converges _ (hc i) (hL i) _ _ (he i) _
      (fun t ↦ hW t i)

/-- 12.24.7. P/H: exactly the stationary D4/moment comparison of .6.
C: the same unique configuration has a decreasing Euclidean squared
distance from every affine solution; the full summed derivative is the
negative sum of row contractions. Each row has its explicit exponential
bound and strict negative derivative away from its center. Nonreciprocal
cross moments remain allowed: positivity is derived from stationary D4,
not assumed as reciprocal writes or supplied distance descent. Steps: none. -/
@[clause "12.24" 7]
theorem result_12_24_7_L598 (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (hβ1 : β < 1)
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i) (d : Fin N → EuclideanSpace ℝ (Fin N)) :
    ∃ center : Fin N → EuclideanSpace ℝ (Fin N),
      (∀ i, stationaryLoss S γ M β (a i) (center i) = d i) ∧
      ∀ W : ℝ → Fin N → EuclideanSpace ℝ (Fin N),
      (∀ t i, HasDerivAt (fun s ↦ W s i) (d i-stationaryLoss S γ M β (a i) (W t i)) t) →
      (∀ t, HasDerivAt (fun s ↦ ∑ i,euclideanDistance (center i) (W s i))
        (-(∑ i,inner ℝ (W t i-center i) (stationaryLoss S γ M β (a i) (W t i-center i)))) t) ∧
      Antitone (fun t ↦ ∑ i,euclideanDistance (center i) (W t i)) ∧
      (∀ i t, 0 ≤ t → euclideanDistance (center i) (W t i) ≤
        Real.exp (-2*(M*β*a i)*t)*euclideanDistance (center i) (W 0 i)) ∧
      (∀ i t, W t i ≠ center i →
        -inner ℝ (W t i-center i) (stationaryLoss S γ M β (a i) (W t i-center i)) < 0) := by
  classical
  obtain ⟨center,he,_⟩ := result_12_24_6_L598 S γ hγ hM hβ hβ1 a ha d
  refine ⟨center,he,fun W hW ↦ ?_⟩
  have hL i := stationaryLoss_coercive S γ hγ hM hβ hβ1 (ha i)
  have hc i : 0 < M*β*a i := mul_pos (mul_pos hM hβ) (ha i)
  have hb i := affine_distance_bound _ (hc i) (hL i) _ _ (he i) _ (fun t ↦ hW t i)
  refine ⟨fun t ↦ ?_,fun s t hst ↦ Finset.sum_le_sum (fun i _ ↦ (hb i).2.1 hst),
    fun i t ht ↦ (hb i).2.2 t ht,fun i t hne ↦ ?_⟩
  · simpa only [Finset.sum_neg_distrib] using HasDerivAt.fun_sum
      (u := Finset.univ) (fun i _ ↦ (hb i).1 t)
  · have hz : 0 < ‖W t i-center i‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    exact neg_neg_of_pos ((mul_pos (hc i) hz).trans_le (hL i _))

end
end MindFormal.A595Carried

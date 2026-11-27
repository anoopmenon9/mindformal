import MindFormal.Chapters.Ch07.A595Carried.Stationary
import MindFormal.Tools.A595Carried.AffinePotential
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped Topology BigOperators

/-- 12.24.8. P: stationary linear D4 traces with finite second moments,
constant positive gain, grounded binding fraction, nonnegative presence
weights and positive mean receiver activities. H: the additional weighted
reciprocal two-time activity integral RC6.6 vanishes; fixed finite forcing
moments are d. The improper integrals and their relation to K are derived
from D4, stationarity, finite second moments and Fubini, not postulated
symmetry of K. C: reciprocity is equivalent to K symmetry; the full affine
row drift is minus the Euclidean gradient of the explicit quadratic
potential. Each potential has a unique minimizer at the unique row root
and a positive quadratic gap away from it. This is the source's stationary
constant-coefficient comparison, not a claim of general actual-experience
closure or a potential for arbitrary changing native histories. Steps: none. -/
@[clause "12.24" 8]
theorem result_12_24_8_L598 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {Λ : Type*} [Fintype Λ]
    (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ) (hγ : ∀ k,0 ≤ γ k)
    {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (hβ1 : β < 1)
    (a : Fin N → ℝ) (ha : ∀ i,0 < a i) (d : Fin N → EuclideanSpace ℝ (Fin N))
    (hr : ReciprocalLags S γ) :
    (ReciprocalLags S γ ↔ ∀ j l,traceMomentMatrix S γ j l=traceMomentMatrix S γ l j) ∧
    ∃ center : Fin N → EuclideanSpace ℝ (Fin N),
      (∀ i,stationaryLoss S γ M β (a i) (center i)=d i) ∧
      (∀ i z,HasGradientAt (affinePotential (stationaryLoss S γ M β (a i)) (d i))
        (stationaryLoss S γ M β (a i) z-d i) z) ∧
      (∀ i z,affinePotential (stationaryLoss S γ M β (a i)) (d i) z-
        affinePotential (stationaryLoss S γ M β (a i)) (d i) (center i) ≥
          (1/2 : ℝ)*(M*β*a i)*‖z-center i‖^2) ∧
      (∀ i z,z ≠ center i →
        affinePotential (stationaryLoss S γ M β (a i)) (d i) (center i)<
          affinePotential (stationaryLoss S γ M β (a i)) (d i) z) := by
  obtain ⟨center,he,_⟩ := result_12_24_6_L598 S γ hγ hM hβ hβ1 a ha d
  have hs i := stationaryLoss_symmetric S γ hr M β (a i)
  have hg i z := affinePotential_gap _ (hs i) (he i) z
  have hb i z := stationaryLoss_coercive S γ hγ hM hβ hβ1 (ha i) (z-center i)
  refine ⟨reciprocalLags_iff S γ,center,he,
    fun i z ↦ affinePotential_gradient _ (hs i) _ z,?_,?_⟩
  · intro i z
    rw [hg]
    nlinarith [hb i z]
  · intro i z hz
    have hp : 0 < (M*β*a i)*‖z-center i‖^2 := mul_pos
      (mul_pos (mul_pos hM hβ) (ha i))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)))
    nlinarith [hg i z,hb i z]

end
end MindFormal.A595Carried

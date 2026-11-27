import MindFormal.Tools.A617Settling.ShiftIdentity
import MindFormal.Tools.GroupsWorld.RowCovarianceAlgebra
import MindFormal.Tools.DeterministicBrownianShift.JointTranslation
set_option linter.style.header false

/-! Corrected bounded test integrals with deterministic energy have the
original Gaussian distribution under the jointly adapted likelihood.
This is derived by normalizing every scalar shift of the actual loading. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Fintype J] [IsProbabilityMeasure μ] in
theorem finiteRow_smul [Finite J] (T : ℝ≥0) (c : ℝ)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    finiteRow T (fun j ↦ c • f j) = c • finiteRow T f := by
  apply Subtype.ext
  rfl

theorem itoVec_smul (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (c : ℝ)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVec hB T (fun j ↦ c • f j) = c • itoVec hB T f := by
  simp only [itoVec, map_smul, Finset.smul_sum]

omit [Fintype J] in
theorem finiteEnergy_smul [Finite J] (T : ℝ≥0) (c : ℝ)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    rowEnergyPath (finiteRow T (fun j ↦ c • f j)) T =ᵐ[μ]
      fun ω ↦ c ^ 2 * rowEnergyPath (finiteRow T f) T ω := by
  rw [finiteRow_smul, ← rowCovPath_self]
  filter_upwards [rowCovPath_smul_left c (finiteRow T f) (c • finiteRow T f),
    rowCovPath_smul_right c (finiteRow T f) (finiteRow T f)] with ω hl hr
  rw [hl T, hr T, rowCovPath_self]
  ring

def correctedTest (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) (ω : Ω) : ℝ :=
  (itoVec hB T g : Ω → ℝ) ω - rowCovPath (finiteRow T f) (finiteRow T g) T ω

theorem correctedTest_measurable (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) : Measurable (correctedTest hB T f g) :=
  (Lp.stronglyMeasurable (itoVec hB T g)).measurable.sub
    (((rowCovPath_adapted (finiteRow T f) (finiteRow T g) T).measurable).mono (ℱ.le T) le_rfl)

theorem mgf_correctedTest (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (hg : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |g j p| ≤ L)
    (Q : ℝ) (hQ : rowEnergyPath (finiteRow T g) T =ᵐ[μ] fun _ ↦ Q) (c : ℝ) :
    mgf (correctedTest hB T f g) (boundedTilt hB T f) c = Real.exp (Q * c ^ 2 / 2) := by
  have ha j : ∀ᵐ p ∂predMeasure ℱ μ T, |(f j + c • g j) p| ≤ K + |c| * L := by
    filter_upwards [hf j, hg j, Lp.coeFn_add (f j) (c • g j), Lp.coeFn_smul c (g j)]
      with p hp hq he hs
    rw [he, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans (add_le_add hp
      (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left hq (abs_nonneg c)))
  have hn := boundedLikelihood_normalized hB T (fun j ↦ f j + c • g j)
    (K + |c| * L) (add_nonneg hK (mul_nonneg (abs_nonneg c) hL)) ha
  have he : (fun ω ↦ boundedLikelihood hB T f ω *
      Real.exp (c * correctedTest hB T f g ω)) =ᵐ[μ]
        fun ω ↦ Real.exp (Q * c ^ 2 / 2) *
          boundedLikelihood hB T (fun j ↦ f j + c • g j) ω := by
    filter_upwards [boundedLikelihood_shift hB T f (fun j ↦ c • g j),
      Lp.coeFn_smul c (itoVec hB T g),
      rowCovPath_smul_right c (finiteRow T f) (finiteRow T g),
      finiteEnergy_smul T c g, hQ] with ω hz hi hc hsq hq
    rw [hz, itoVec_smul, hi, Pi.smul_apply, smul_eq_mul, hsq, hq, finiteRow_smul, hc T]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    dsimp only [correctedTest]
    ring
  rw [mgf, boundedTilt, integral_withDensity_eq_integral_toReal_smul₀
    (boundedLikelihood_measurable hB T f).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [boundedLikelihood, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  change (∫ ω, boundedLikelihood hB T f ω * Real.exp (c * correctedTest hB T f g ω) ∂μ) = _
  rw [integral_congr_ae he, integral_const_mul, hn.2, mul_one]

theorem correctedTest_hasLaw (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (hg : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |g j p| ≤ L)
    (Q : ℝ≥0) (hQ : rowEnergyPath (finiteRow T g) T =ᵐ[μ] fun _ ↦ (Q : ℝ)) :
    HasLaw (correctedTest hB T f g) (gaussianReal 0 Q) (boundedTilt hB T f) := by
  let := boundedTilt_isProbabilityMeasure hB T f K hK hf
  apply DeterministicBrownianShift.hasLaw_of_gaussian_mgf
    (correctedTest_measurable hB T f g).aemeasurable 0 Q
  funext c
  simpa only [zero_mul, zero_add] using mgf_correctedTest hB T f g K L hK hL hf hg Q hQ c

end
end MindFormal.A617Settling

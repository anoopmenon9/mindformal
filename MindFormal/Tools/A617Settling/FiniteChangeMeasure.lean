import MindFormal.Tools.A617Settling.DeterministicEnergy
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The bounded adapted likelihood preserves the joint distribution of all
corrected deterministic tests. The proof identifies every linear projection;
scalar marginal identities are not used as a substitute for joint independence. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] [Fintype J] in
def finiteRowLinear [Finite J] (T : ℝ≥0) :
    (J → Lp ℝ 2 (predMeasure ℱ μ T)) →ₗ[ℝ] OriginalRow ℱ μ T J where
  toFun := finiteRow T
  map_add' f g := finiteRow_add T f g
  map_smul' c f := finiteRow_smul T c f

def timeLift (T : ℝ≥0) :
    (J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ)))) →ₗ[ℝ]
      (J → Lp ℝ 2 (predMeasure ℱ μ T)) where
  toFun g j := deterministicLp T (g j)
  map_add' f g := by
    funext j
    exact map_add (deterministicLp (ℱ := ℱ) (μ := μ) T) (f j) (g j)
  map_smul' c f := by
    funext j
    exact map_smul (deterministicLp (ℱ := ℱ) (μ := μ) T) c (f j)

omit [Fintype J] in
theorem timeLift_sum_bound {K : Type*} [Fintype K] (T : ℝ≥0)
    (g : K → J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ)))) (a : K → ℝ)
    (L : ℝ) (hg : ∀ k j, ∀ᵐ p ∂predMeasure ℱ μ T,
      |timeLift (ℱ := ℱ) (μ := μ) T (g k) j p| ≤ L) :
    ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T,
      |timeLift (ℱ := ℱ) (μ := μ) T (∑ k, a k • g k) j p| ≤ ∑ k, |a k| * L := by
  intro j
  have hm : timeLift (ℱ := ℱ) (μ := μ) T (∑ k, a k • g k) j =
      ∑ k, a k • timeLift (ℱ := ℱ) (μ := μ) T (g k) j := by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  rw [hm]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ a k • timeLift T (g k) j),
    ae_all_iff.mpr (fun k ↦ Lp.coeFn_smul (a k) (timeLift T (g k) j)),
    ae_all_iff.mpr (fun k ↦ hg k j)] with p hp hs hb
  rw [hp]
  simp only [hs, Pi.smul_apply, smul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _))

theorem correctedTest_timeSum {K : Type*} [Fintype K]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (g : K → J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ)))) (a : K → ℝ) :
    correctedTest hB T f (timeLift T (∑ k, a k • g k)) =ᵐ[μ]
      fun ω ↦ ∑ k, a k * correctedTest hB T f (timeLift T (g k)) ω := by
  let I := DeterministicBrownianShift.Joint.linearIntegral hB T
  let R := (finiteRowLinear (J := J) (ℱ := ℱ) (μ := μ) T).comp (timeLift T)
  have hi : (I (∑ k, a k • g k) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ k, a k * I (g k) ω := by
    rw [map_sum]
    simp only [map_smul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ a k • I (g k)),
      ae_all_iff.mpr fun k ↦ Lp.coeFn_smul (a k) (I (g k))] with ω hω hh
    simpa only [Pi.smul_apply, smul_eq_mul, hh] using hω
  have hr : R (∑ k, a k • g k) = ∑ k, a k • R (g k) := by simp only [map_sum, map_smul]
  have hc : rowCovPath (finiteRow T f) (R (∑ k, a k • g k)) T =ᵐ[μ]
      fun ω ↦ ∑ k, a k * rowCovPath (finiteRow T f) (R (g k)) T ω := by
    rw [hr]
    filter_upwards [rowCovPath_sum_right Finset.univ (finiteRow T f)
      (fun k ↦ a k • R (g k)), ae_all_iff.mpr fun k ↦
        rowCovPath_smul_right (a k) (finiteRow T f) (R (g k))] with ω hs hm
    rw [hs T]
    exact Finset.sum_congr rfl fun k _ ↦ hm k T
  simp only [I, DeterministicBrownianShift.Joint.linearIntegral_eq] at hi
  filter_upwards [hi, hc] with ω hω hh
  change itoVec hB T (timeLift T (∑ k, a k • g k)) ω -
    rowCovPath (finiteRow T f) (R (∑ k, a k • g k)) T ω = _
  simp only [timeLift, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hω, hh, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [correctedTest, mul_sub]
    rfl

theorem finite_corrected_identDistrib {K : Type*} [Finite K]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ C)
    (g : K → J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))))
    (hg : ∀ k j, ∀ᵐ p ∂predMeasure ℱ μ T,
      |timeLift (ℱ := ℱ) (μ := μ) T (g k) j p| ≤ L) :
    IdentDistrib (fun ω k ↦ correctedTest hB T f (timeLift T (g k)) ω)
      (fun ω k ↦ DeterministicBrownianShift.Joint.linearIntegral hB T (g k) ω)
      (boundedTilt hB T f) μ := by
  let := Fintype.ofFinite K
  let := boundedTilt_isProbabilityMeasure hB T f C hC hf
  let I := DeterministicBrownianShift.Joint.linearIntegral hB T
  have hac := (boundedTilt_equivalent hB T f).1
  have hx : AEMeasurable (fun ω k ↦ correctedTest hB T f (timeLift T (g k)) ω)
      (boundedTilt hB T f) :=
    AEMeasurable.of_eval fun k ↦ (correctedTest_measurable hB T f _).aemeasurable
  have hy : AEMeasurable (fun ω k ↦ I (g k) ω) μ :=
    AEMeasurable.of_eval fun _ ↦ (Lp.aestronglyMeasurable _).aemeasurable
  refine ⟨hx, hy, Measure.ext_of_charFunDual ?_⟩
  funext A
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable A.measurable.aemeasurable hx,
    AEMeasurable.map_map_of_aemeasurable A.measurable.aemeasurable hy]
  let a : K → ℝ := fun k ↦ A (Pi.single k 1)
  let h := ∑ k, a k • g k
  let Q := DeterministicBrownianShift.Joint.energy T h
  have he : rowEnergyPath (finiteRow T (timeLift (ℱ := ℱ) (μ := μ) T h)) T
      =ᵐ[μ] fun _ ↦ (Q : ℝ) := by
    simpa only [Q, DeterministicBrownianShift.Joint.energy_coe, timeLift,
      LinearMap.coe_mk, AddHom.coe_mk] using
      deterministic_energy (ℱ := ℱ) (μ := μ) T h
  have hX : HasLaw (correctedTest hB T f (timeLift T h)) (gaussianReal 0 Q)
      (boundedTilt hB T f) := correctedTest_hasLaw hB T f (timeLift T h) C
        (∑ k, |a k| * L) hC (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hL)
        hf (timeLift_sum_bound T g a L hg) Q he
  have hY : HasLaw (I h) (gaussianReal 0 Q) μ :=
    by simpa only [I, DeterministicBrownianShift.Joint.linearIntegral_eq, Q] using
      DeterministicBrownianShift.Joint.integral_hasLaw hB T h
  have hXX : HasLaw (A ∘ (fun ω k ↦ correctedTest hB T f (timeLift T (g k)) ω))
      (gaussianReal 0 Q) (boundedTilt hB T f) := hX.congr (by
    filter_upwards [hac.ae_le (correctedTest_timeSum hB T f g a)] with ω hω
    change A (fun k ↦ correctedTest hB T f (timeLift T (g k)) ω) = _
    rw [DeterministicBrownianShift.Joint.projection_sum, hω]
    )
  have hi : (I h : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ k, a k * I (g k) ω := by
    dsimp only [h]
    rw [map_sum]
    simp only [map_smul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ a k • I (g k)),
      ae_all_iff.mpr fun k ↦ Lp.coeFn_smul (a k) (I (g k))] with ω hω hh
    simpa only [Pi.smul_apply, smul_eq_mul, hh] using hω
  have hYY : HasLaw (A ∘ (fun ω k ↦ I (g k) ω)) (gaussianReal 0 Q) μ := hY.congr (by
    filter_upwards [hi] with ω hω
    change A (fun k ↦ I (g k) ω) = _
    rw [DeterministicBrownianShift.Joint.projection_sum, hω]
    )
  rw [hXX.map_eq, hYY.map_eq]

end
end MindFormal.A617Settling

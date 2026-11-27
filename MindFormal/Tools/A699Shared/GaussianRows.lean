import MindFormal.Tools.A699Shared.DeterministicBracket
import MindFormal.Tools.A617Settling.FiniteChangeMeasure
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open A617Settling
open scoped NNReal ENNReal
variable {Ω J I : Type*} [mΩ : MeasurableSpace Ω] [Finite J] [Fintype I]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Finite J] [IsProbabilityMeasure μ] in
theorem row_sum_bound (T : ℝ≥0) (f : I → OriginalRow ℱ μ T J)
    (a : I → ℝ) (K : ℝ)
    (hf : ∀ i j, ∀ᵐ p ∂predMeasure ℱ μ T, |f i j p| ≤ K) :
    ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T,
      |(∑ i, a i • f i) j p| ≤ ∑ i, |a i| * K := by
  intro j
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ a i • f i j),
    ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul (a i) (f i j)),
    ae_all_iff.mpr (fun i ↦ hf i j)] with p hp hs hb
  rw [hp]
  simp only [hs, Pi.smul_apply, smul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _))

theorem row_sum_energy (T : ℝ≥0) (f : I → OriginalRow ℱ μ T J) (a : I → ℝ) :
    ∀ᵐ ω ∂μ, ∀ t, rowEnergyPath (∑ i, a i • f i) t ω =
      ∑ i, ∑ k, a i * a k * rowCovPath (f i) (f k) t ω := by
  filter_upwards [rowCovPath_sum_left Finset.univ (fun i ↦ a i • f i)
      (∑ i, a i • f i),
    ae_all_iff.mpr (fun i ↦ rowCovPath_smul_left (a i) (f i) (∑ k, a k • f k)),
    ae_all_iff.mpr (fun i ↦ rowCovPath_sum_right Finset.univ (f i) (fun k ↦ a k • f k)),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr fun k ↦
      rowCovPath_smul_right (a k) (f i) (f k))] with ω hsum hmul hsum' hmul' t
  rw [← rowCovPath_self, hsum t]
  apply Finset.sum_congr rfl
  intro i _
  rw [hmul i t, hsum' i t, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hmul' i k t, mul_assoc]

theorem row_deterministic_bracket_hasLaw (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (Q : ℝ≥0) (hQ : rowEnergyPath f T =ᵐ[μ] fun _ ↦ (Q : ℝ)) :
    HasLaw (rowIntegral hB T f : Ω → ℝ) (gaussianReal 0 Q) μ := by
  let : Fintype J := Fintype.ofFinite J
  have he : finiteRow T (fun j ↦ f j) = f := by apply Subtype.ext; rfl
  rw [rowIntegral_finite]
  exact deterministic_bracket_hasLaw hB T f K hK hf Q (he.symm ▸ hQ)

omit [Fintype I] in
/-- Joint Gaussianity of original adapted integrals with deterministic
integrated cross-energy. All finite linear projections are evaluated by
the proved bounded exponential identity. This retains the joint law, even
when the predictable rows themselves are random and mutually dependent. -/
theorem deterministic_cross_bracket_gaussian [Finite I]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ i j, ∀ᵐ p ∂predMeasure ℱ μ T, |f i j p| ≤ K)
    (C : I → I → ℝ) (hC : ∀ i k, rowCovPath (f i) (f k) T =ᵐ[μ] fun _ ↦ C i k) :
    HasGaussianLaw (fun ω i ↦ (rowIntegral hB T (f i) : Ω → ℝ) ω) μ := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hx : AEMeasurable (fun ω i ↦ (rowIntegral hB T (f i) : Ω → ℝ) ω) μ :=
    .of_eval fun i ↦ (Lp.aestronglyMeasurable _).aemeasurable
  refine ⟨hx, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  let a : I → ℝ := fun i ↦ L (Pi.single i 1)
  let g := ∑ i, a i • f i
  let q : ℝ := ∑ i, ∑ k, a i * a k * C i k
  have hq : rowEnergyPath g T =ᵐ[μ] fun _ ↦ q := by
    filter_upwards [row_sum_energy T f a,
      ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr fun k ↦ hC i k)] with ω hs hc
    rw [hs T]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hc i k]
  have hq0 : 0 ≤ q := by
    obtain ⟨ω, hω⟩ := hq.exists
    change rowEnergyPath g T ω = q at hω
    rw [← hω]
    exact integral_nonneg fun _ ↦ rowEnergyDensity_nonneg _ _
  have hg := row_deterministic_bracket_hasLaw hB T g (∑ i, |a i| * K)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hK)
    (row_sum_bound T f a K hf) ⟨q, hq0⟩ hq
  have hi : (rowIntegral hB T g : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ i, a i * rowIntegral hB T (f i) ω := by
    dsimp only [g]
    rw [map_sum]
    simp only [map_smul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i ↦ a i • rowIntegral hB T (f i)),
      ae_all_iff.mpr fun i ↦ Lp.coeFn_smul (a i) (rowIntegral hB T (f i))]
      with ω hω hh
    simpa only [Pi.smul_apply, smul_eq_mul, hh] using hω
  let : IsGaussian (gaussianReal 0 ⟨q, hq0⟩) := isGaussian_gaussianReal _ _
  have hl := hg.hasGaussianLaw.congr (hi.trans (.of_forall fun ω ↦ by
    exact (DeterministicBrownianShift.Joint.projection_sum L _).symm))
  rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hx]
  exact hl.isGaussian_map

end
end MindFormal.A699Shared

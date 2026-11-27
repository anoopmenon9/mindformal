import MindFormal.Run.A699Shared.NormInnovation
import MindFormal.Tools.A699Shared.VectorBrownian
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem unitNativeRow_cross (a : A)
    (c d : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    {χ ψ : ℝ} (hχ : 0 < χ) (hψ : 0 < ψ)
    (hc : ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2 = χ ^ 2)
    (hd : ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) d j) ^ 2 = ψ ^ 2)
    (hcd : ∀ᵐ ω ∂μ, ∀ t, ∑ j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j *
      (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) d j = 0)
    (T : ℝ≥0) : rowCovDensity (unitNativeRow E a c χ T) (unitNativeRow E a d ψ T)
      =ᵐ[predMeasure ℱ μ T] fun _ ↦ 0 := by
  let u := unitNativeLoading E a c χ
  let v := unitNativeLoading E a d ψ
  have hu := unitNativeLoading_progressive E a c χ
  have hv := unitNativeLoading_progressive E a d ψ
  have hb := unitNativeLoading_bound E a c χ
  have hdB := unitNativeLoading_bound E a d ψ
  have hum := stronglyMeasurable_boundedPredVersion hu 1 hb (measurable_progressive_path hu)
  have hvm := stronglyMeasurable_boundedPredVersion hv 1 hdB (measurable_progressive_path hv)
  have he : ∀ᵐ p ∂predMeasure ℱ μ T,
      ∑ j, boundedPredVersion 1 u p j * boundedPredVersion 1 v p j = 0 := by
    apply ae_predMeasure_of_ae_ae
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp hum.measurable).mul
          ((measurable_pi_apply j).comp hvm.measurable)) measurable_const
    · filter_upwards [unitNativeLoading_original E a c hχ hc,
        unitNativeLoading_original E a d hψ hd, hcd] with ω hcω hdω hcross
      filter_upwards [ae_boundedPredVersion_eq hb (measurable_progressive_path hu) ω,
        ae_boundedPredVersion_eq hdB (measurable_progressive_path hv) ω] with t ht hs
      rw [ht, hs, hcω t, hdω t]
      simp only [div_mul_div_comm, ← Finset.sum_div, hcross t, zero_div]
  filter_upwards [he, ae_all_iff.mpr fun j ↦ progressiveRow_ae hu 1 hb T j,
    ae_all_iff.mpr fun j ↦ progressiveRow_ae hv 1 hdB T j] with p hp hcω hdω
  rw [rowCovDensity, tsum_fintype]
  exact (Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·) (hcω j) (hdω j)).trans hp

/-- The normalized native innovations form a Brownian bank in the full
original filtration when their actual positive constant norms and zero
cross-products hold. Loading directions may rotate with every native
state coordinate. No independence of activities, writers, or targets is
assumed; the innovation independence is derived from their actual rows. -/
theorem normInnovation_filtration (a : A)
    (c : I → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : I → ℝ)
    (hχ : ∀ i, 0 < χ i)
    (hn : ∀ i, ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (c i) j) ^ 2 =
        χ i ^ 2)
    (ho : ∀ i k, i ≠ k → ∀ᵐ ω ∂μ, ∀ t, ∑ j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (c i) j *
      (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (c k) j = 0) :
    BrownianFiltration μ ℱ (fun i ↦ normInnovation E a (c i) (χ i)) := by
  classical
  apply brownianFiltration_of_orthonormal_rows hB
  · intro i t
    exact rowCont_adapted hB _ _ t
  · intro i
    exact progressiveIntegral_continuous _ _ _ hB
  · intro T
    refine ⟨fun i ↦ unitNativeRow E a (c i) (χ i) T, ?_, ?_⟩
    · intro i k
      by_cases he : i = k
      · subst k
        simpa only [rowCovDensity_self, ite_true] using
          unitNativeRow_energy E a (c i) (hχ i) (hn i) T
      · simpa only [he, ite_false] using
          unitNativeRow_cross E a (c i) (c k) (hχ i) (hχ k) (hn i) (hn k) (ho i k he) T
    · intro i t ht
      exact (progressiveIntegral_horizon (unitNativeLoading_progressive E a (c i) (χ i)) 1
        (unitNativeLoading_bound E a (c i) (χ i)) hB T).mono fun ω hω ↦ hω t ht

end
end MindFormal.A699Shared

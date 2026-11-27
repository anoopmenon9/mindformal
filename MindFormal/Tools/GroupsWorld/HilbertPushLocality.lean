import MindFormal.Tools.GroupsWorld.HilbertFiniteVariation
import MindFormal.Tools.GroupsWorld.HilbertLocality
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Locality of the free path and its actual minimal regulator. Equality
of stochastic integrands is used in the predictable measure, before any
samplewise pasting of regulators. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

namespace HSLipschitzCoeff

theorem freePath_eq_until (hB : BrownianFiltration μ ℱ B)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (c c' : HSLipschitzCoeff ℱ I J) (x₀ : Ω → I → ℝ)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (he : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (X z) = c'.drift z (Y z) ∧ c.amp z (X z) = c'.amp z (Y z)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      c.freePath hB x₀ X t ω = c'.freePath hB x₀ Y t ω := by
  let S := stopSet τ
  have hS : MeasurableSet[ℱ.predictable] S := measurableSet_stopSet hτ
  have hd : ∀ᵐ z ∂(predMeasure ℱ μ T),
      S.indicator (rateDiff c c' X Y) z = 0 := by
    filter_upwards [he] with z hz
    by_cases hs : z ∈ S
    · simp only [indicator_of_mem hs, rateDiff, (hz hs).1, sub_self]
    · exact indicator_of_notMem hs _
  have ha : ∀ᵐ z ∂(predMeasure ℱ μ T),
      S.indicator (fun z ↦ c.amp z (X z) - c'.amp z (Y z)) z = 0 := by
    filter_upwards [he] with z hz
    by_cases hs : z ∈ S
    · simp only [indicator_of_mem hs, (hz hs).2, sub_self]
    · exact indicator_of_notMem hs _
  have hd0 (u : ℝ≥0) : (∫⁻ z in cutSet u,
      ‖S.indicator (rateDiff c c' X Y) z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) = 0 := by
    calc _ = ∫⁻ _z in cutSet u, ‖(0 : I → ℝ)‖ₑ ^ 2 ∂(predMeasure ℱ μ T) :=
        lintegral_congr_ae ((ae_restrict_of_ae hd).mono fun _ h ↦ by rw [h])
      _ = 0 := by simp
  have ha0 (u : ℝ≥0) : (∑ i, ∑' j, ∫⁻ z in cutSet u,
      ‖restrictRow T S hS (c.ampRows X i - c'.ampRows Y i) j z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T)) = 0 := by
    rw [ampRows, ampRows, hilbertLoading_restricted_sub_energy]
    calc _ = ∫⁻ _z in cutSet u, ‖(0 : HilbertLoading I J)‖ₑ ^ 2
          ∂(predMeasure ℱ μ T) :=
        lintegral_congr_ae ((ae_restrict_of_ae ha).mono fun _ h ↦ by rw [h])
      _ = 0 := by simp
  obtain ⟨hm, hc⟩ := stopDiff_regular hB hS c c' X Y
  have hz (n : ℕ) : ∀ᵐ ω ∂μ,
      (⨆ r ≤ (n : ℝ≥0), ‖stopDiff hB hS c c' X Y r ω‖ₑ) = 0 := by
    have hb := lintegral_iSup_stopDiff_sq hB hS c c' X Y n
    rw [hd0, ha0, mul_zero, mul_zero, add_zero, mul_zero] at hb
    have h0 := (lintegral_eq_zero_iff'
      ((aemeasurable_iSup_le hm hc (n : ℝ≥0)).pow_const 2)).mp (le_antisymm hb zero_le)
    filter_upwards [h0] with ω hω
    simpa using hω
  filter_upwards [freePath_stopTime_sub hB hτ c c' x₀ X Y, ae_all_iff.mpr hz]
    with ω hf hzω t ht
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have h0 : stopDiff hB hS c c' X Y t ω = 0 := by
    apply enorm_eq_zero.mp
    apply le_antisymm _ zero_le
    exact (le_iSup₂ (f := fun r (_ : r ≤ (n : ℝ≥0)) ↦
      ‖stopDiff hB hS c c' X Y r ω‖ₑ) t hn).trans (hzω n).le
  have hf' := hf t
  rw [stopTime_of_le ht, h0, sub_eq_zero] at hf'
  exact hf'

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld

import MindFormal.Tools.A699Shared.ScalarOriginalItoAt
import MindFormal.Tools.GroupsWorld.TimeVariation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

def scalarItoGenerator {T : ℝ≥0} (r : OriginalRow ℱ μ T J)
    (f : ℝ → ℝ) (X b : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  deriv f (X s ω) * b s ω +
    (1 / 2 : ℝ) * (deriv (deriv f) (X s ω) * rowEnergyDensity r (s, ω))

set_option maxHeartbeats 1000000 in
-- The simultaneous formula transports horizon rows, Stieltjes integrals and their versions.
/-- Reflected scalar Itô on one event at every time in the horizon, with
the original transformed stochastic row and the physical floor push.
Takes the actual native decomposition, integrable drift and minimal
zero-floor regulator. Constructs the identity, including singular floor
increments and the quadratic-energy correction; neither a transformed
SDE nor a martingale identity is supplied. Sol consumers instantiate a
stopped native path and the constructed calibration test. -/
theorem reflected_original_ito_all (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (r : OriginalRow ℱ μ T J) (c : Ω → ℝ) (A X b K : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s, X s ω = c ω + A s ω + rowCont hB T r s ω)
    (hc : Measurable c) (hA : ∀ s, Measurable (A s))
    (hp : IsStronglyPredictable ℱ X) (hXc : ∀ ω, Continuous fun s ↦ X s ω)
    (hb : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ b s ω) (Ioc 0 T) timeMeasure)
    (hAK : ∀ᵐ ω ∂μ, ∀ s ∈ Icc 0 T,
      A s ω = timePrimitive T (fun t ↦ b t ω) s + K s ω)
    (hKc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ K s ω) (Icc 0 T))
    (hKm : ∀ᵐ ω ∂μ, MonotoneOn (fun s ↦ K s ω) (Icc 0 T))
    (hKf : ∀ᵐ ω ∂μ, ∀ a d : ℝ≥0, a ≤ d → d ≤ T →
      (∀ s ∈ Icc a d, 0 < X s ω) → K a ω = K d ω)
    (hXp : ∀ᵐ ω ∂μ, ∀ s ∈ Icc 0 T, 0 ≤ X s ω)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ s ω, |deriv f (X s ω)| ≤ C) :
    ∀ᵐ ω ∂μ, ∀ s ≤ T, f (X s ω) - f (X 0 ω) =
      (∫ t in Ioc 0 s, scalarItoGenerator r f X b t ω ∂timeMeasure) +
        deriv f 0 * (K s ω - K 0 ω) + rowCont hB T (scalarItoRow T r hp hf hC) s ω := by
  have hKv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ K s ω) (Icc 0 T) := by
    filter_upwards [hKc, hKm] with ω hc hm
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact hm.boundedVariationOn fun t ht ↦ by simpa only [Real.norm_eq_abs] using hD t ht
  have hAc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A s ω) (Icc 0 T) := by
    filter_upwards [hb, hAK, hKc] with ω hb ha hk
    exact ((timePrimitive_continuous T _ hb).continuousOn.add hk).congr
      (fun s hs ↦ ha s hs)
  have hAv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T) := by
    filter_upwards [hb, hAK, hKv] with ω hb ha hk
    unfold BoundedVariationOn
    rw [eVariationOn.congr ha]
    exact boundedVariationOn_add_real (timePrimitive_boundedVariation T _ hb) hk
  have hE : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ rowEnergyDensity r (s, ω))
      (Ioc 0 T) timeMeasure := by
    exact (integrable_of_integrable_trim ℱ.predictable_le_prod
      (rowEnergyDensity_integrable r)).prod_left_ae
  have hfirst : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ deriv f (X s ω) * b s ω)
      (Ioc 0 T) timeMeasure := by
    filter_upwards [hb] with ω hb
    exact IntegrableOn.continuousOn_mul_of_subset
      (((hf.continuous_deriv (by norm_num)).comp (hXc ω)).continuousOn)
      hb isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hsecond : ∀ᵐ ω ∂μ, IntegrableOn
      (fun s ↦ deriv (deriv f) (X s ω) * rowEnergyDensity r (s, ω))
      (Ioc 0 T) timeMeasure := by
    filter_upwards [hE] with ω he
    have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hf2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv (by norm_num)
    exact IntegrableOn.continuousOn_mul_of_subset (hf2.comp (hXc ω)).continuousOn
      he isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hgen : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ scalarItoGenerator r f X b s ω)
      (Ioc 0 T) timeMeasure := by
    filter_upwards [hfirst, hsecond] with ω h1 h2
    exact h1.add (h2.const_mul (1 / 2))
  have hAt (S : ℝ≥0) (hST : S ≤ T) : ∀ᵐ ω ∂μ,
      f (X S ω) - f (X 0 ω) =
        timePrimitive T (fun s ↦ scalarItoGenerator r f X b s ω) S +
          deriv f 0 * (K S ω - K 0 ω) + rowCont hB T (scalarItoRow T r hp hf hC) S ω := by
    have hi := scalar_original_ito_at hB T r c A X hX hc hA hAc hAv hp hXc hf hC hST
    filter_upwards [hi, hb, hAK, hKc, hKm, hKf, hXp, hKv, hfirst, hsecond]
      with ω hi hb ha hk hm hflat hpos hv h1 h2
    have hbS := hb.mono_set (Ioc_subset_Ioc_right hST)
    have hkS := hk.mono (Icc_subset_Icc_right hST)
    have hvS := hv.mono (Icc_subset_Icc_right hST)
    have hg : ContinuousOn (fun s ↦ deriv f (X s ω)) (Icc 0 S) :=
      ((hf.continuous_deriv (by norm_num)).comp (hXc ω)).continuousOn
    have he : EqOn (fun s ↦ A s ω)
        (fun s ↦ timePrimitive S (fun t ↦ b t ω) s + K s ω) (Icc 0 S) := by
      intro s hs
      change A s ω = timePrimitive S (fun t ↦ b t ω) s + K s ω
      rw [ha s ⟨hs.1, hs.2.trans hST⟩]
      simp only [timePrimitive, min_eq_left hs.2, min_eq_left (hs.2.trans hST)]
    have hfloor : StieltjesParts.localIntegral S (fun s ↦ K s ω)
        (fun s ↦ deriv f (X s ω)) = deriv f 0 * (K S ω - K 0 ω) := by
      apply floor_stieltjes_value S _ (fun s ↦ X s ω) _ _
        (hm.mono (Icc_subset_Icc_right hST)) hkS hg
      · intro s hs
        exact hpos s ⟨hs.1, hs.2.trans hST⟩
      · intro s _ hs
        rw [hs]
      · intro a d had hd ht
        exact hflat a d had (hd.trans hST) ht
    rw [StieltjesParts.localIntegral_congr S _ he,
      A605Feature.stieltjes_add S _ _ _ (timePrimitive_boundedVariation S _ hbS) hvS
        (timePrimitive_continuous S _ hbS).continuousOn hkS hg,
      localIntegral_timePrimitive S _ _ hbS hg, hfloor] at hi
    rw [timePrimitive, min_eq_left hST]
    have hgint : (∫ s in Ioc 0 S, scalarItoGenerator r f X b s ω ∂timeMeasure) =
        (∫ s in Ioc 0 S, deriv f (X s ω) * b s ω ∂timeMeasure) +
          (1 / 2 : ℝ) * ∫ s in Ioc 0 S,
            deriv (deriv f) (X s ω) * rowEnergyDensity r (s, ω) ∂timeMeasure := by
      exact (integral_add (h1.mono_set (Ioc_subset_Ioc_right hST))
        ((h2.mono_set (Ioc_subset_Ioc_right hST)).const_mul (1 / 2))).trans
          (by rw [integral_const_mul])
    rw [hgint]
    linarith
  have hclamp : ∀ᵐ ω ∂μ, Continuous fun s ↦ K (min s T) ω :=
    hKc.mono fun ω hω ↦ hω.comp_continuous (continuous_id.min continuous_const)
      (fun s ↦ ⟨bot_le, min_le_right s T⟩)
  have hleft : ∀ᵐ ω ∂μ, Continuous fun s ↦ f (X (min s T) ω) - f (X 0 ω) :=
    Eventually.of_forall fun ω ↦
      (hf.continuous.comp ((hXc ω).comp (continuous_id.min continuous_const))).sub continuous_const
  have hright : ∀ᵐ ω ∂μ, Continuous fun s ↦
      timePrimitive T (fun t ↦ scalarItoGenerator r f X b t ω) s +
        deriv f 0 * (K (min s T) ω - K 0 ω) +
          rowCont hB T (scalarItoRow T r hp hf hC) (min s T) ω := by
    filter_upwards [hgen, hclamp, rowCont_continuous hB T (scalarItoRow T r hp hf hC)]
      with ω hg hk hr
    exact ((timePrimitive_continuous T _ hg).add
      ((hk.sub continuous_const).const_mul _)).add
        (hr.comp (continuous_id.min continuous_const))
  have hall := continuous_versions_indistinguishable hleft hright (fun s ↦ by
    filter_upwards [hAt (min s T) (min_le_right s T)] with ω hω
    simpa only [timePrimitive, min_assoc, min_self] using hω)
  filter_upwards [hall] with ω hω s hs
  simpa only [min_eq_left hs, timePrimitive] using hω s

end
end MindFormal.A699Shared

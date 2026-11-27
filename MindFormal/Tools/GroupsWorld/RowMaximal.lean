import MindFormal.Tools.GroupsWorld.ContinuousIdentification
import MindFormal.Tools.ItoStopping
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-!
S² estimates and uniqueness for the completed original continuous row.
The finite approximations converge in expected squared uniform distance,
not only at individually chosen times.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem continuous_versions_indistinguishable {M N : ℝ≥0 → Ω → ℝ}
    (hM : ∀ᵐ ω ∂μ, Continuous fun t ↦ M t ω)
    (hN : ∀ᵐ ω ∂μ, Continuous fun t ↦ N t ω)
    (hMN : ∀ t, M t =ᵐ[μ] N t) :
    ∀ᵐ ω ∂μ, ∀ t, M t ω = N t ω :=
  ae_forall_eq_of_continuous hM hN hMN

theorem rowCont_unique (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) {M : ℝ≥0 → Ω → ℝ}
    (hM : ∀ᵐ ω ∂μ, Continuous fun t ↦ M t ω)
    (hversion : ∀ t, M t =ᵐ[μ] ⇑(rowSlice hB T t f)) :
    ∀ᵐ ω ∂μ, ∀ t, M t ω = rowCont hB T f t ω :=
  continuous_versions_indistinguishable hM (rowCont_continuous hB T f)
    (fun t ↦ (hversion t).trans (rowCont_version hB T t f).symm)

omit [IsProbabilityMeasure μ] in
theorem lintegral_enorm_sq_of_ae_Lp {X : Ω → ℝ} (Z : Lp ℝ 2 μ)
    (hX : X =ᵐ[μ] ⇑Z) :
    ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖Z‖ ^ 2) := by
  calc
    _ = ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hX] with ω hω
      rw [hω]
    _ = ENNReal.ofReal (‖Z‖ ^ 2) := by
      rw [lintegral_enorm_sq (Lp.memLp Z), lp_integral_sq]

/-- Full-row maximal difference bound. There is no finite-source or
independence-of-integrands premise. -/
theorem rowCont_maximal_sub (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) :
    ∫⁻ ω, (⨆ t ≤ T, ‖rowCont hB T f t ω - rowCont hB T g t ω‖ₑ) ^ 2 ∂μ
      ≤ 4 * ENNReal.ofReal (‖f - g‖ ^ 2) := by
  have hm := (rowCont_martingale hB T f).sub (rowCont_martingale hB T g)
  have hc : ∀ᵐ ω ∂μ, Continuous fun t ↦ rowCont hB T f t ω - rowCont hB T g t ω := by
    filter_upwards [rowCont_continuous hB T f, rowCont_continuous hB T g] with ω hf hg
    exact hf.sub hg
  have hv : (fun ω ↦ rowCont hB T f T ω - rowCont hB T g T ω)
      =ᵐ[μ] ⇑(rowIntegral hB T f - rowIntegral hB T g) :=
    ((rowCont_terminal hB T f).sub (rowCont_terminal hB T g)).trans (Lp.coeFn_sub _ _).symm
  have hmoment := lintegral_enorm_sq_of_ae_Lp _ hv
  rw [rowIntegral_sub_norm] at hmoment
  simpa only [Pi.sub_apply, hmoment] using martingale_sup_sq hm hc T

/-- Expected squared uniform distance from any original finite sum. -/
theorem rowCont_finite_maximal (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (s : Finset J) :
    ∫⁻ ω, (⨆ t ≤ T, ‖rowCont hB T f t ω - finiteIntegral B T f s t ω‖ₑ) ^ 2 ∂μ
      ≤ 4 * ENNReal.ofReal
        (‖rowIntegral hB T f - ∑ j ∈ s, ito hB j T (f j)‖ ^ 2) := by
  have hm := (rowCont_martingale hB T f).sub (finiteIntegral_martingale hB T f s)
  have hc : ∀ᵐ ω ∂μ, Continuous fun t ↦ rowCont hB T f t ω - finiteIntegral B T f s t ω := by
    filter_upwards [rowCont_continuous hB T f, finiteIntegral_continuous hB T f s]
      with ω hf hs
    exact hf.sub hs
  have hv : (fun ω ↦ rowCont hB T f T ω - finiteIntegral B T f s T ω)
      =ᵐ[μ] ⇑(rowIntegral hB T f - ∑ j ∈ s, ito hB j T (f j)) := by
    refine ((rowCont_terminal hB T f).sub (finiteIntegral_version hB T f s T)).trans ?_
    simpa only [min_self, ito] using (Lp.coeFn_sub _ _).symm
  simpa only [Pi.sub_apply, lintegral_enorm_sq_of_ae_Lp _ hv] using martingale_sup_sq hm hc T

/-- All original finite partial sums converge in S². Consequently any
exhaustion has the same limit; the construction's fast subsequence is not
an additional source specification. -/
theorem rowCont_finiteSums_S2 (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    Tendsto (fun s : Finset J ↦ ∫⁻ ω,
      (⨆ t ≤ T, ‖rowCont hB T f t ω - finiteIntegral B T f s t ω‖ₑ) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hn : Tendsto (fun s : Finset J ↦
      ‖rowIntegral hB T f - ∑ j ∈ s, ito hB j T (f j)‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds (x := rowIntegral hB T f)).sub
        (rowIntegral_finiteSums hB T f)).norm
  have hb : Tendsto (fun s : Finset J ↦ 4 * ENNReal.ofReal
      (‖rowIntegral hB T f - ∑ j ∈ s, ito hB j T (f j)‖ ^ 2)) atTop (𝓝 0) := by
    have hz := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hn.pow 2)
    simpa only [Function.comp_def, zero_pow (by decide : 2 ≠ 0),
      ENNReal.ofReal_zero, mul_zero] using
      (ENNReal.continuous_const_mul (a := 4) (by norm_num)).tendsto _ |>.comp hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ ↦ bot_le) (rowCont_finite_maximal hB T f)

end
end MindFormal.GroupsWorld

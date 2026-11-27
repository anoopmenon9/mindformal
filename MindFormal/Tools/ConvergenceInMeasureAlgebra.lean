import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory Filter Topology

/-- A continuous real function of two quantities converging in probability converges in
probability. The subsequence proof requires only finite measure and measurable approximants. -/
theorem tendstoInMeasure_real_comp₂ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : ∀ n, AEMeasurable (g n) μ)
    (hfl : TendstoInMeasure μ f atTop f₀) (hgl : TendstoInMeasure μ g atTop g₀)
    {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    TendstoInMeasure μ (fun n ω ↦ H (f n ω, g n ω)) atTop (fun ω ↦ H (f₀ ω, g₀ ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n ↦
    (hH.measurable.comp_aemeasurable ((hf n).prodMk (hg n))).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨is, his, hif⟩ := (hfl.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hkg⟩ := (hgl.comp (hns.comp his).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨is ∘ ks, his.comp hks, ?_⟩
  filter_upwards [hif, hkg] with ω hfω hgω
  exact hH.tendsto _ |>.comp ((hfω.comp hks.tendsto_atTop).prodMk_nhds hgω)

end
end MindFormal

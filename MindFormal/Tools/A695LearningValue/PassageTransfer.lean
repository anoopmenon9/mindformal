import MindFormal.Tools.A695LearningValue.PassageMixture
import Mathlib.Probability.IdentDistrib

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A finite error outside a priced bad event transfers passage limits
without replacing the original model's random entering state or driver.
Both shifted comparison levels converge to the atom-free limiting level. -/
theorem passage_transfer_tendsto (X Y : ℕ → Ω → ℝ) (Z : ℕ → S → ℝ) (W : S → ℝ)
    (α : ℝ) (hZ : ∀ n, Measurable (Z n)) (hW : Measurable W)
    (hlim : ∀ᵐ s ∂ν, Tendsto (fun n ↦ Z n s) atTop (𝓝 (W s)))
    (hn : ν {s | W s = α} = 0) (hlaw : ∀ n, IdentDistrib (Y n) (Z n) μ ν)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (bad : ℕ → Set Ω)
    (hbad : Tendsto (fun n ↦ μ.real (bad n)) atTop (𝓝 0))
    (herr : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ω ∉ bad n → |X n ω - Y n ω| ≤ δ n) :
    Tendsto (fun n ↦ μ.real {ω | α ≤ X n ω}) atTop (𝓝 (ν.real {s | α ≤ W s})) := by
  have hp := passage_measure_tendsto ν atTop (fun n s ↦ Z n s+δ n) W α
    (fun n ↦ (hZ n).add_const _) hW (by
      filter_upwards [hlim] with s hs
      simpa only [add_zero] using hs.add hδ) hn
  have hm := passage_measure_tendsto ν atTop (fun n s ↦ Z n s-δ n) W α
    (fun n ↦ (hZ n).sub_const _) hW (by
      filter_upwards [hlim] with s hs
      simpa only [sub_zero] using hs.sub hδ) hn
  have hpr : Tendsto (fun n ↦ ν.real {s | α ≤ Z n s+δ n}) atTop
      (𝓝 (ν.real {s | α ≤ W s})) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hp
  have hmr : Tendsto (fun n ↦ ν.real {s | α ≤ Z n s-δ n}) atTop
      (𝓝 (ν.real {s | α ≤ W s})) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hmr.sub hbad)
    (by simpa only [add_zero] using hpr.add hbad)
  · filter_upwards [herr] with n herrn
    have he := ((hlaw n).comp (measurable_id.sub_const (δ n))).measure_mem_eq
      (s := Ici α) measurableSet_Ici
    have hsub : μ.real {ω | α ≤ Y n ω-δ n} ≤
        μ.real ({ω | α ≤ X n ω} ∪ bad n) := by
      apply ENNReal.toReal_mono (measure_ne_top μ _)
      apply measure_mono_ae
      filter_upwards [herrn] with ω hω hy
      by_cases hb : ω ∈ bad n
      · exact Or.inr hb
      · exact Or.inl (by
          change α ≤ X n ω
          change α ≤ Y n ω-δ n at hy
          linarith [(abs_le.mp (hω hb)).1])
    have hh := hsub.trans (measureReal_union_le _ _)
    have hr := congrArg ENNReal.toReal he
    change μ.real {ω | α ≤ Y n ω-δ n}=ν.real {s | α ≤ Z n s-δ n} at hr
    rw [hr] at hh
    linarith
  · filter_upwards [herr] with n herrn
    have he := ((hlaw n).comp (measurable_id.add_const (δ n))).measure_mem_eq
      (s := Ici α) measurableSet_Ici
    have hsub : μ.real {ω | α ≤ X n ω} ≤
        μ.real ({ω | α ≤ Y n ω+δ n} ∪ bad n) := by
      apply ENNReal.toReal_mono (measure_ne_top μ _)
      apply measure_mono_ae
      filter_upwards [herrn] with ω hω hx
      by_cases hb : ω ∈ bad n
      · exact Or.inr hb
      · exact Or.inl (by
          change α ≤ Y n ω+δ n
          change α ≤ X n ω at hx
          linarith [(abs_le.mp (hω hb)).2])
    have hh := hsub.trans (measureReal_union_le _ _)
    have hr := congrArg ENNReal.toReal he
    change μ.real {ω | α ≤ Y n ω+δ n}=ν.real {s | α ≤ Z n s+δ n} at hr
    rw [hr] at hh
    exact hh

end
end MindFormal.A695LearningValue

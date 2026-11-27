/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Gaps
import MindFormal.Run.A1059GeneralNoiseLongRun.Omission

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1059GeneralNoiseLongRun
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming A1043LongRunAttention
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- **Unbounded gaps, (17).** With at least two contents, almost surely every content has, for
every `D`, two consecutive native selections more than `D` apart. -/
theorem long_gaps (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (F : (Fin n → T → ℝ) → ℝ)
    {Fb : ℝ} (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (h2 : 2 ≤ N) (i : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ D : ℝ, ∃ k₁ k₂ t₁ t₂,
      (E.data.toPhysicalNoiseData.globalData ω).event true k₁ = some (t₁, i) ∧
      (E.data.toPhysicalNoiseData.globalData ω).event true k₂ = some (t₂, i) ∧ t₁ < t₂ ∧
      D < t₂ - t₁ ∧ ∀ k u, (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, i) →
        u ∉ Ioo t₁ t₂ := by
  obtain ⟨j, hji⟩ : ∃ j : Fin N, j ≠ i := by
    by_cases h : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h' ↦ by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' ↦ h (by rw [← h'])⟩
  filter_upwards [cover_recurrence E F hY hF hpos hind, omit_recurrence E F hY hF hpos hind j]
    with ω hrec hom D
  set G := E.data.toPhysicalNoiseData.globalData ω
  obtain ⟨k₀, u₀, h₀, -⟩ := hrec 0 i
  obtain ⟨t, ht, hst⟩ := hom u₀ (max D 0 + 1)
  obtain ⟨k₃, u₃, h₃, hu₃⟩ := hrec (t + (max D 0 + 1)) i
  obtain ⟨k₁, k₂, t₁, t₂, he₁, he₂, hlt, hgap, hno⟩ := gap_of_stretch G
    (by positivity : (0 : ℝ) ≤ max D 0 + 1) h₀ ht h₃ hu₃
    (fun k u he hu ↦ hji.symm (hst k u i he hu))
  exact ⟨k₁, k₂, t₁, t₂, he₁, he₂, hlt, by linarith [le_max_left D 0], hno⟩


end
end MindFormal.A1059GeneralNoiseLongRun

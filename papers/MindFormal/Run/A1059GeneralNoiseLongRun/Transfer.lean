/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Transfer
import MindFormal.Run.A1059GeneralNoiseLongRun.Excursions

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1059GeneralNoiseLongRun
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming A1043LongRunAttention
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- **The finite certificate and its chance (28)–(29).** On a general native run with constant activity rows only, from every
origin `s` through `H > 0`: on every event `Env` on which each content's actual target
stays within `ε_i` of its reference target along its own pulse, and which fails with chance at
most `ε_T`, every content's activity stays within `ε_i(1 − e^{−νr})` and the noise margins `2h_i`,
`4h_i` of its reference, with chance at least `1 − ε_T − 2Σ_i exp(−h_i²/(2G_i²H))`. -/
theorem certificate_chance (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (s H : ℝ≥0) (hH : 0 < H)
    (Toff Tatt ε h : Fin N → ℝ) (hh : ∀ i, 0 < h i) {Env : Set Ω}
    (henv : ∀ ω ∈ Env, ∀ i, ∀ u ∈ Ioc 0 (H : ℝ),
      |(E.data.toPhysicalNoiseData.globalData ω).target i (s + u) - (Toff i + (Tatt i - Toff i) *
        (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i)| ≤ ε i)
    {εT : ℝ} (hεT : E.ground.μ.real Envᶜ ≤ εT) :
    1 - εT - ∑ i, 2 * Real.exp (-(h i ^ 2 / (2 * loadNormSq (actRow E i) * H))) ≤
      E.ground.μ.real {ω | ∀ i, ∀ r ∈ Icc (0 : ℝ) H,
        expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r -
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) - 2 * h i ≤
            mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ∧
        mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ≤
          expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r +
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) + 4 * h i} := by
  have hw := window_excursion E s H hH (c := id) h (fun i ↦ Real.sqrt (loadNormSq (actRow E i)))
    hh (fun i ↦ le_rfl)
  simp only [id, Real.sq_sqrt (loadNormSq_nonneg _)] at hw
  set Exc := {ω | ∀ i, ∀ r ∈ Icc (0 : ℝ) H,
    |innov (E.data.toPhysicalNoiseData.globalData ω) i s r| < h i}
  have hsub : Env ∩ Exc ⊆ {ω | ∀ i, ∀ r ∈ Icc (0 : ℝ) H,
      expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r -
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) - 2 * h i ≤
            mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ∧
        mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state (s + r)) i ≤
          expConv E.mind.drift.activity.ν
            (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state s) i)
            (fun u ↦ Toff i + (Tatt i - Toff i) *
              (E.data.toPhysicalNoiseData.globalData ω).pulse (s + u) i) r +
          ε i * (1 - Real.exp (-E.mind.drift.activity.ν * r)) + 4 * h i} := by
    rintro ω ⟨hω, hx⟩ i r hr
    exact pulse_transfer _ i s.coe_nonneg hr.1 (fun u hu ↦ henv ω hω i u
      ⟨hu.1, hu.2.trans hr.2⟩) (fun u hu ↦ (hx i u ⟨hu.1, hu.2.trans hr.2⟩).le)
  have hcov : Exc ⊆ (Env ∩ Exc) ∪ Envᶜ := by
    intro ω hω
    by_cases h' : ω ∈ Env
    · exact Or.inl ⟨h', hω⟩
    · exact Or.inr h'
  have h1 : E.ground.μ.real Exc ≤ E.ground.μ.real (Env ∩ Exc) + E.ground.μ.real Envᶜ :=
    (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h2 := measureReal_mono hsub (measure_ne_top E.ground.μ _)
  linarith


end
end MindFormal.A1059GeneralNoiseLongRun

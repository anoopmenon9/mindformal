/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1046GeneralNoiseAttention.Excursions
import MindFormal.Run.A1046GeneralNoiseAttention.Departure
import MindFormal.Chapters.Unplaced.A1029AttentionTiming.Clauses
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1046GeneralNoiseAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration A716RecallConsumers
open MindFormal.A1029AttentionTiming (innov pulseDwell dwellCount)
open scoped NNReal ENNReal
universe uΩ uT uΛ uJ uData

/-- Finite original innovations with bounded stopped predictable coefficients, on a
native general-noise run: stopped confidence, and unstopped confidence paying exit. -/
def excursionLaw : Prop :=
  ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {N n : ℕ} {T : Type uT} {Λ : Type uΛ} {J : Type uJ}
      [Fintype T] [Fintype Λ] [Fintype J]
      {𝒩 : NoiseCase.{uΩ, max uΛ uT, uJ, uData} Ω (CoordinateIndex (Fin N) n T Λ) J}
      (E : NoiseExperiment Ω N n T Λ J 𝒩) (s H : ℝ≥0)
      {D : Type} [Fintype D] (c : D → CoordinateIndex (Fin N) n T Λ)
      (W : OriginalWindow E s H c) (h G : D → ℝ),
      (∀ d, 0 < h d) → (∀ d, 0 < G d) →
      (∀ d, ∀ᵐ z ∂predMeasure (elapsedFiltration E.ground.filtration s) E.ground.μ H,
        ∑ j, (W.coefficient d j z) ^ 2 ≤ G d ^ 2) →
      (1 - ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) ≤
        E.ground.μ.real {ω | ∀ d, ∀ r ≤ H,
          |stoppedProcess (fun t ω ↦
            (E.data.toPhysicalNoiseData.globalData ω).driver (s + t) (c d) -
            (E.data.toPhysicalNoiseData.globalData ω).driver s (c d)) W.exit r ω| < h d}) ∧
      (max 0 (1 - ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) -
        E.ground.μ.real {ω | W.exit ω < H}) ≤
        E.ground.μ.real {ω | ∀ d, ∀ r ≤ H,
          |(E.data.toPhysicalNoiseData.globalData ω).driver (s + r) (c d) -
            (E.data.toPhysicalNoiseData.globalData ω).driver s (c d)| < h d})

theorem excursion_law : excursionLaw := by
  intro Ω _ N n T Λ J _ _ _ 𝒩 E s H D _ c W h G hh hG hbound
  exact ⟨native_stopped_excursions E s H c W h G hh hG hbound,
    native_excursions E s H c W h G hh hG hbound⟩

/-- **P2.3.2, L1046.** The full reference clock and native reflection, target-average,
comparison, qualification and release branches (4)–(7) are retained from `marginLaw`.
The additional confidence statement is for every general `NoiseExperiment`, every elapsed
origin and finite horizon, and every finite list of original innovation rows with bounded
predictable stopped coefficients, including state-dependent coefficients. `OriginalWindow`
specifies those coefficients on the original ground and identifies their primitive stopped
integral before the run is constructed; it supplies no corridor, chance, target or winner.
The simultaneous stopped corridor costs at most `2 Σ exp(-h_d²/(2 G_d² H))`, without
independence between rows. Transfer to the actual unstopped innovations additionally pays
`Pr(exit < H)`, with lower bound clipped at zero. A global coefficient bound uses exit infinity.
The targets, input, relations, values and writers remain those of the moving native run;
reflection is only at zero. The reference zero-noise clock is a comparison, and failure of a
sufficient margin is not an impossibility. The earlier constant-noise support is preserved. -/
@[clause "P2.3" 2]
theorem result_P2_3_2_L1046 : A1029AttentionTiming.marginLaw ∧ excursionLaw :=
  ⟨A1029AttentionTiming.margin_law, excursion_law⟩

/-- The numerical conditional departure bound (11)–(13) on the original general run,
with only the incumbent and rival activity rows constrained to constant original loadings. -/
def departureLaw : Prop :=
  ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {N n : ℕ} {T : Type uT} {Λ : Type uΛ} {J : Type uJ}
      [Fintype T] [Fintype Λ] [Fintype J] {𝒩 : NoiseCase.{uΩ, max uΛ uT, uJ, uData} Ω (CoordinateIndex (Fin N) n T Λ) J}
      (E : NoiseExperiment Ω N n T Λ J 𝒩) {i j : Fin N} [ActivityRow E i] [ActivityRow E j]
      {A : Set Ω},
      (∀ z, E.mind.reads.attention z = z.val.1) → E.mind.reads.awarenessBar = 0 →
      E.mind.reads.attentionBar ≤ 0 →
      0 < loadNormSq (actRow E i) →
      0 < loadNormSq (actRow E j) →
      ProbabilityTheory.IndepFun
        (fun ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω)
        (fun ω t ↦ loadedSum (actRow E j) E.ground.brownian t ω)
        E.ground.μ →
      MeasurableSet[E.ground.filtration 0] A →
      (∀ ω ∈ A, (E.data.toPhysicalNoiseData.globalData ω).event true 0 = some (0, i)) →
      let ρ := E.mind.pause true
      let ν := E.mind.drift.activity.ν
      let Tmax := 1 - E.mind.drift.activity.g
      let ϑ := Real.exp (-ν * ρ)
      let K := Tmax ^ 2 + loadNormSq (actRow E i) / ν
      let b := (1 - ϑ) * K
      let h := Real.sqrt (loadNormSq (actRow E i)) *
        Real.sqrt (2 * ρ * Real.log 4)
      let U := ϑ * Real.sqrt (2 * K) + Tmax * (1 - ϑ) + 4 * h
      let V := loadNormSq (actRow E j) *
        (1 - Real.exp (-2 * ν * ρ)) / (2 * ν)
      let π := 1 / 2 * (ProbabilityTheory.gaussianReal 0 1).real (Ici (U / Real.sqrt V))
      ENNReal.ofReal ρ * E.ground.μ A ≤
          ∫⁻ ω in A, pulseDwell (E.data.toPhysicalNoiseData.globalData ω) 0 i ∂E.ground.μ ∧
        ∫⁻ ω in A, pulseDwell (E.data.toPhysicalNoiseData.globalData ω) 0 i ∂E.ground.μ ≤
          ENNReal.ofReal ρ * ((∫⁻ ω in A, ENNReal.ofReal
              (mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state 0) i ^ 2)
                ∂E.ground.μ) / ENNReal.ofReal b +
            ENNReal.ofReal (2 / π) * E.ground.μ A) ∧
        ∀ ω ∈ A, ∀ M : ℕ, dwellCount (E.data.toPhysicalNoiseData.globalData ω) 0 i = M →
          ∃ l, l ≠ i ∧
            (E.data.toPhysicalNoiseData.globalData ω).event true M = some (M * ρ, l)

theorem departure_law : departureLaw := by
  intro Ω _ N n T Λ J _ _ _ 𝒩 E i j _ _ A hY hα hι hGi hGj hind hA hsel
  have h := departure_mean E hY hα hι hGi hGj hind hA hsel
  exact ⟨h.1, h.2, fun ω hω M hM ↦ departure_other E hY hα hι (hsel ω hω) hM⟩

/-- **P2.3.3, L1046.** In every general `NoiseExperiment` with the continuously eligible
activity read `Y=x`, awareness bar zero and attention bar at most zero, let the incumbent
and a rival have independent positive constant original activity innovations. `ActivityRow`
fixes only each named activity amplitude and identifies its primitive original driver;
no other activity, relation or value loading is constrained to be constant. Other noises
may depend on state and may be correlated with these two, and all writers and targets stay live.
With `ρ` the pause, `ϑ=exp(-νρ)`, `K=(1-g)²+G_i²/ν`, `b=(1-ϑ)K`,
`h_i=G_i sqrt(2ρ log 4)`, `U=ϑ sqrt(2K)+(1-g)(1-ϑ)+4h_i`,
`V=G_j²(1-exp(-2νρ))/(2ν)` and `π=½ Φbar(U/sqrt(V))`, every event A known at the initial
selection has `ρ Pr(A) ≤ E[1_A d_i] ≤ ρ(E[1_A x_i(0)²]/b+2 Pr(A)/π)`.
The native release ending a finite uninterrupted dwell selects another content at that time.
This is finite for a specified finite initial state, or whenever the displayed entering second
moment is finite; arbitrary heavy-tailed starts are retained without an unconditional finite
mean assertion. The old combined departure theorem is also retained, including its admitted
positive-noise common-source witness with infinite lock: nonzero noise alone does not give
departure. There is no activity cap, frozen writer or balanced-tour conclusion. -/
@[clause "P2.3" 3]
theorem result_P2_3_3_L1046 : A1029AttentionTiming.departureLaw ∧ departureLaw :=
  ⟨A1029AttentionTiming.departure_law, departure_law⟩

end
end MindFormal.A1046GeneralNoiseAttention

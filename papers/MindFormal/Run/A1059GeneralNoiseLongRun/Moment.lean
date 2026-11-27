/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1059GeneralNoiseLongRun.Support

set_option linter.style.header false
set_option linter.style.longLine false

/-! Conditional activity-moment contraction on every general native noise
experiment with constant activity rows only. Relation and value noise remain unrestricted. -/

namespace MindFormal.A1059GeneralNoiseLongRun
noncomputable section
open Set MeasureTheory A1029AttentionTiming
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- (6)'s `𝒳* = N T⁺² + Σ_i G_i²/ν`, written content by content. -/
def momentStar (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] : ℝ :=
  ∑ i, ((1 - E.mind.drift.activity.g) ^ 2 + loadNormSq (actRow E i) / E.mind.drift.activity.ν)

/-- The activity moment `𝒳(t) = Σ_i x_i(t)²`. -/
def actMoment (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, act E i t ω ^ 2

theorem actMoment_nonneg (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (t : ℝ≥0) (ω : Ω) :
    0 ≤ actMoment E t ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem actMoment_adapted (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (t : ℝ≥0) :
    Measurable[E.ground.filtration t] (actMoment E t) := by
  unfold actMoment
  exact Finset.measurable_sum _ fun i _ ↦ ((act_adapted E i t).measurable).pow_const 2

theorem momentStar_nonneg (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] : 0 ≤ momentStar E :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _)
    (div_nonneg (loadNormSq_nonneg _) E.mind.drift.activity.ν_pos.le)

/-- **(12) for the activity moment.** -/
theorem sum_moment (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (s r : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[E.ground.filtration s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (actMoment E (s + r) ω) ∂E.ground.μ ≤
      ENNReal.ofReal (Real.exp (-E.mind.drift.activity.ν * r)) *
          ∫⁻ ω in A, ENNReal.ofReal (actMoment E s ω) ∂E.ground.μ +
        ENNReal.ofReal ((1 - Real.exp (-E.mind.drift.activity.ν * r)) * momentStar E) *
          E.ground.μ A := by
  set e := Real.exp (-E.mind.drift.activity.ν * r)
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := E.mind.drift.activity.ν_pos; nlinarith [r.coe_nonneg])
  have hsplit : ∀ t ω, ENNReal.ofReal (actMoment E t ω) =
      ∑ i, ENNReal.ofReal (act E i t ω ^ 2) := fun t ω ↦
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _
  have hmeas : ∀ t i, Measurable fun ω ↦ ENNReal.ofReal (act E i t ω ^ 2) := fun t i ↦
    ((act_measurable E i t).pow_const 2).ennreal_ofReal
  simp_rw [hsplit]
  rw [lintegral_finsetSum _ fun i _ ↦ hmeas _ i, lintegral_finsetSum _ fun i _ ↦ hmeas _ i]
  calc ∑ i, ∫⁻ ω in A, ENNReal.ofReal (act E i (s + r) ω ^ 2) ∂E.ground.μ
      ≤ ∑ i, (ENNReal.ofReal e * ∫⁻ ω in A, ENNReal.ofReal (act E i s ω ^ 2) ∂E.ground.μ +
          ENNReal.ofReal ((1 - e) * ((1 - E.mind.drift.activity.g) ^ 2 +
            loadNormSq (actRow E i) / E.mind.drift.activity.ν)) * E.ground.μ A) :=
        Finset.sum_le_sum fun i _ ↦ act_moment E i s r hA
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (by linarith)
            (add_nonneg (sq_nonneg _) (div_nonneg (loadNormSq_nonneg _)
              E.mind.drift.activity.ν_pos.le)), ← Finset.mul_sum]
        rfl


end
end MindFormal.A1059GeneralNoiseLongRun

/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1059GeneralNoiseLongRun.Support

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1059GeneralNoiseLongRun
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming A1043LongRunAttention
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

attribute [local instance] Classical.propDecidable

/-- **The original-noise excursion probability.** From any origin `s ≥ 0`, for finitely many
activity innovations with amplitude norms at most `G_d`, the simultaneous excursions stay below
`h_d` through `H` with probability at least `1 − 2Σ_d exp[−h_d²/(2G_d²H)]`. -/
theorem window_excursion (E : NoiseExperiment Ω N n T Λ J 𝒩) [∀ i, ActivityRow E i] (s H : ℝ≥0) (hH : 0 < H)
    {D : Type*} [Fintype D] (c : D → Fin N) (h G : D → ℝ) (hh : ∀ d, 0 < h d)
    (hG : ∀ d, Real.sqrt (loadNormSq (actRow E (c d))) ≤ G d) :
    1 - ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) ≤
      E.ground.μ.real {ω | ∀ d, ∀ r ∈ Icc (0 : ℝ) H,
        |innov (E.data.toPhysicalNoiseData.globalData ω) (c d) s r| < h d} := by
  have hprob := E.ground.probability
  set B := E.ground.brownian
  let B' : J → ℝ≥0 → Ω → ℝ := fun j t ω ↦ B j (s + t) ω - B j s ω
  have hB' : ∀ j, IsBrownianReal (B' j) E.ground.μ := fun j ↦ (E.ground.isBrownian j).shift s
  have hind : iIndepFun (fun j ω ↦ fun t ↦ B' j t ω) E.ground.μ :=
    E.ground.joint_independent.comp (fun _ (x : ℝ≥0 → ℝ) t ↦ x (s + t) - x s)
      (fun _ ↦ by fun_prop)
  have hbad := loaded_excursion_union hB' hind (fun d ↦ actRow E (c d))
    H hH h G hh hG
  have hsum : ∑ d ∈ Finset.univ.filter (fun d ↦ actRow E (c d) ≠ 0),
      2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) ≤
      ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
  set good := {ω | ∀ d, ∀ r ∈ Icc (0 : ℝ) H,
    |innov (E.data.toPhysicalNoiseData.globalData ω) (c d) s r| < h d}
  set bad := {ω | ∃ d, ∃ t ≤ H, h d ≤ |loadedSum (actRow E (c d)) B' t ω|}
  have hnull : E.ground.μ {ω | ¬ ActivityGood E ω} = 0 :=
    ae_iff.mp (activity_good_ae E)
  have hcover : goodᶜ ⊆ bad ∪ {ω | ¬ ActivityGood E ω} := by
    intro ω hω
    by_cases hg : ActivityGood E ω
    · left
      simp only [good, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hω
      obtain ⟨d, r, hr, hle⟩ := hω
      refine ⟨d, r.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hr.2, ?_⟩
      have heq : innov (E.data.toPhysicalNoiseData.globalData ω) (c d) s r =
          loadedSum (actRow E (c d)) B' r.toNNReal ω := by
        unfold innov
        rw [activity_driver E hg, activity_driver E hg]
        unfold loadedSum
        rw [← Finset.sum_sub_distrib]
        congr 1; funext j
        have : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
          rw [Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]
        simp only [B', this, Real.toNNReal_coe]
        ring
      rwa [heq] at hle
    · right; exact hg
  have hmeas : E.ground.μ.real goodᶜ ≤ ∑ d, 2 * Real.exp (-(h d ^ 2 / (2 * G d ^ 2 * H))) := by
    calc E.ground.μ.real goodᶜ
        ≤ E.ground.μ.real (bad ∪ {ω | ¬ ActivityGood E ω}) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ E.ground.μ.real bad + E.ground.μ.real {ω | ¬ ActivityGood E ω} :=
          measureReal_union_le _ _
      _ ≤ _ := by
          have hn' : E.ground.μ.real {ω | ¬ ActivityGood E ω} = 0 := by
            rw [measureReal_def, hnull, ENNReal.toReal_zero]
          rw [hn', add_zero]
          exact hbad.trans hsum
  have hsplit : 1 ≤ E.ground.μ.real good + E.ground.μ.real goodᶜ := by
    rw [← probReal_univ (μ := E.ground.μ), ← union_compl_self good]
    exact measureReal_union_le _ _
  linarith


end
end MindFormal.A1059GeneralNoiseLongRun

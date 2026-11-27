/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! Failure sets are charged in means and in every two-sided median. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem bounded_failure_mean {f : Ω → ℝ} {G : Set Ω} {n N ε : ℝ}
    (hG : MeasurableSet G) (hf : Integrable f μ) (hN : 0 ≤ n + N)
    (hbase : ∀ᵐ ω ∂μ, -N ≤ f ω) (hgood : ∀ᵐ ω ∂μ, ω ∈ G → n ≤ f ω)
    (hprob : 1 - ε ≤ μ.real G) :
    n * (1 - ε) - N * ε ≤ ∫ ω, f ω ∂μ := by
  have hi : Integrable (fun ω ↦ G.indicator (fun _ ↦ n + N) ω - N) μ :=
    ((integrable_const (n + N)).indicator hG).sub (integrable_const N)
  have hmono : ∀ᵐ ω ∂μ, G.indicator (fun _ ↦ n + N) ω - N ≤ f ω := by
    filter_upwards [hbase, hgood] with ω hω hgω
    by_cases hg : ω ∈ G
    · simp only [indicator_of_mem hg]
      linarith [hgω hg]
    · simpa only [indicator_of_notMem hg, zero_sub] using hω
  have hm := integral_mono_ae hi hf hmono
  rw [integral_sub ((integrable_const (n + N)).indicator hG) (integrable_const N),
    integral_indicator_const _ hG] at hm
  simp only [smul_eq_mul, integral_const, probReal_univ, one_mul] at hm
  nlinarith [mul_le_mul_of_nonneg_left hprob hN]

theorem good_interval_median {f : Ω → ℝ} {G : Set Ω} {l u ε m : ℝ}
    (hG : MeasurableSet G) (hε : ε < 1 / 2) (hprob : 1 - ε ≤ μ.real G)
    (hgood : ∀ᵐ ω ∂μ, ω ∈ G → f ω ∈ Icc l u)
    (hbelow : 1 / 2 ≤ μ.real {ω | f ω ≤ m})
    (habove : 1 / 2 ≤ μ.real {ω | m ≤ f ω}) : m ∈ Icc l u := by
  have hbad : μ.real Gᶜ ≤ ε := by
    rw [measureReal_compl hG, probReal_univ]
    linarith
  constructor
  · by_contra! hm
    have hs : {ω | f ω ≤ m} ≤ᵐ[μ] Gᶜ := hgood.mono fun ω hgoodω hω hg ↦ by
      have hl := (hgoodω hg).1
      exact (not_lt_of_ge hl) (hω.trans_lt hm)
    have hh := ENNReal.toReal_mono (measure_ne_top μ Gᶜ) (measure_mono_ae hs)
    change μ.real {ω | f ω ≤ m} ≤ μ.real Gᶜ at hh
    linarith
  · by_contra! hm
    have hs : {ω | m ≤ f ω} ≤ᵐ[μ] Gᶜ := hgood.mono fun ω hgoodω hω hg ↦ by
      have hu := (hgoodω hg).2
      exact (not_lt_of_ge hω) (hu.trans_lt hm)
    have hh := ENNReal.toReal_mono (measure_ne_top μ Gᶜ) (measure_mono_ae hs)
    change μ.real {ω | m ≤ f ω} ≤ μ.real Gᶜ at hh
    linarith

theorem l2_set_bound {f : Ω → ℝ} {S : Set Ω} {M η : ℝ}
    (hf : MemLp f 2 μ) (h0 : 0 ≤ᵐ[μ] f) (hS : MeasurableSet S)
    (hM : 0 ≤ M) (hsecond : (∫ ω, (f ω) ^ 2 ∂μ) ≤ M ^ 2)
    (hprob : μ.real S ≤ η) : (∫ ω in S, f ω ∂μ) ≤ M * Real.sqrt η := by
  let g : Ω → ℝ := S.indicator (fun _ ↦ 1)
  have hg : MemLp g 2 μ := (memLp_const (1 : ℝ)).indicator hS
  have hg0 : 0 ≤ᵐ[μ] g := .of_forall (fun ω ↦ by
    by_cases hs : ω ∈ S <;> simp [g, hs])
  have hpq : Real.HolderConjugate (2 : ℝ) 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq h0 hg0
    (by simpa using hf) (by simpa using hg)
  have hprod : (fun ω ↦ f ω * g ω) = S.indicator f := by
    funext ω
    by_cases hs : ω ∈ S <;> simp [g, hs]
  have hpow : (fun ω ↦ (g ω) ^ (2 : ℝ)) = g := by
    funext ω
    by_cases hs : ω ∈ S <;> simp [g, hs]
  rw [hprod, integral_indicator hS, hpow] at hh
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  have hgint : (∫ ω, g ω ∂μ) = μ.real S := by
    exact integral_indicator_one hS
  rw [hgint] at hh
  have hfm : Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) ≤ M :=
    (Real.sqrt_le_iff).mpr ⟨hM, hsecond⟩
  exact hh.trans (mul_le_mul hfm (Real.sqrt_le_sqrt hprob) (Real.sqrt_nonneg _) hM)

theorem good_interval_mean {f : Ω → ℝ} {G : Set Ω} {l u η M : ℝ}
    (hG : MeasurableSet G) (hf : MemLp f 2 μ) (h0 : 0 ≤ᵐ[μ] f)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hsecond : (∫ ω, (f ω) ^ 2 ∂μ) ≤ M ^ 2)
    (hprob : 1 - η ≤ μ.real G) (hgood : ∀ᵐ ω ∂μ, ω ∈ G → f ω ∈ Icc l u) :
    l * (1 - η) ≤ ∫ ω, f ω ∂μ ∧
      (∫ ω, f ω ∂μ) ≤ u + M * Real.sqrt η := by
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hbad : μ.real Gᶜ ≤ η := by
    rw [measureReal_compl hG, probReal_univ]
    linarith
  have hL : l * μ.real G ≤ ∫ ω in G, f ω ∂μ := by
    have hh := integral_mono_ae (integrable_const l) hfi.restrict
      (by
        filter_upwards [ae_restrict_mem hG, ae_restrict_of_ae hgood] with ω hω hg
        exact (hg hω).1)
    simpa only [integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, mul_comm] using hh
  have hU : (∫ ω in G, f ω ∂μ) ≤ u * μ.real G := by
    have hh := integral_mono_ae hfi.restrict (integrable_const u)
      (by
        filter_upwards [ae_restrict_mem hG, ae_restrict_of_ae hgood] with ω hω hg
        exact (hg hω).2)
    simpa only [integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, mul_comm] using hh
  have hB := l2_set_bound hf h0 hG.compl hM hsecond hbad
  have hB0 : 0 ≤ ∫ ω in Gᶜ, f ω ∂μ := integral_nonneg_of_ae (ae_restrict_of_ae h0)
  have hs := integral_add_compl hG hfi
  have hg1 : μ.real G ≤ 1 := measureReal_le_one
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hprob hl]
  · nlinarith [mul_le_mul_of_nonneg_left hg1 hu]

end
end MindFormal.CompanionAttention

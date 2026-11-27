import MindFormal.Tools.A595Trade.Stages
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem conditional_stage_tower (past future : MeasurableSpace Ω)
    (hpf : past ≤ future) (hsub : future ≤ mΩ)
    {enter next : Set Ω} (he : MeasurableSet[future] enter)
    (hn : MeasurableSet[mΩ] next) {q : ℝ}
    (hl : ∀ᵐ ω ∂μ, ω ∈ enter → q ≤ μ[next.indicator (1 : Ω → ℝ) | future] ω) :
    ∀ᵐ ω ∂μ, q * μ[enter.indicator (1 : Ω → ℝ) | past] ω ≤
      μ[(enter ∩ next).indicator (1 : Ω → ℝ) | past] ω := by
  have hi : Integrable (next.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hn
  have hie : Integrable (enter.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hsub _ he)
  have hid : μ[(enter ∩ next).indicator (1 : Ω → ℝ) | future] =ᵐ[μ]
      enter.indicator (μ[next.indicator (1 : Ω → ℝ) | future]) := by
    simpa only [indicator_indicator] using condExp_indicator hi he
  have hlo : (fun ω ↦ q * enter.indicator (1 : Ω → ℝ) ω) ≤ᵐ[μ]
      μ[(enter ∩ next).indicator (1 : Ω → ℝ) | future] := by
    filter_upwards [hid, hl] with ω hidω hlω
    rw [hidω]
    by_cases hω : ω ∈ enter
    · simpa only [indicator_of_mem hω, Pi.one_apply, mul_one] using hlω hω
    · simp only [indicator_of_notMem hω, mul_zero, le_refl]
  have hh := condExp_mono (m := past) (hie.const_mul q) integrable_condExp hlo
  have hmul : μ[(fun ω ↦ q * enter.indicator (1 : Ω → ℝ) ω) | past] =ᵐ[μ]
      fun ω ↦ q * μ[enter.indicator (1 : Ω → ℝ) | past] ω :=
    condExp_smul (μ := μ) q (enter.indicator (1 : Ω → ℝ)) past
  have ht := condExp_condExp_of_le (μ := μ) (f := (enter ∩ next).indicator (1 : Ω → ℝ)) hpf hsub
  filter_upwards [hh, hmul, ht] with ω hhω hmω htω
  rw [hmω, htω] at hhω
  exact hhω

theorem stages_conditional_factor {ι : Type*} [Fintype ι]
    (past : MeasurableSpace Ω) (meeting quote assent : ι → Set Ω)
    (rho Q gamma : ι → ℝ) (mq ma : ι → MeasurableSpace Ω)
    (hpq : ∀ i, past ≤ mq i) (hpa : ∀ i, past ≤ ma i)
    (hqsub : ∀ i, mq i ≤ mΩ) (hasub : ∀ i, ma i ≤ mΩ)
    (he : ∀ i, MeasurableSet[mq i] (meeting i))
    (hq : ∀ i, MeasurableSet[mΩ] (quote i)) (ha : ∀ i, MeasurableSet[mΩ] (assent i))
    (heq : ∀ i, MeasurableSet[ma i] (meeting i ∩ quote i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (meeting i ∩ quote i) (meeting j ∩ quote j)))
    (hr : ∀ i, ∀ᵐ ω ∂μ, rho i ≤ μ[(meeting i).indicator (1 : Ω → ℝ) | past] ω)
    (hQ : ∀ i, 0 ≤ Q i) (hg : ∀ i, 0 ≤ gamma i)
    (hql : ∀ i, ∀ᵐ ω ∂μ, ω ∈ meeting i → Q i ≤
      μ[(quote i).indicator (1 : Ω → ℝ) | mq i] ω)
    (hal : ∀ i, ∀ᵐ ω ∂μ, ω ∈ meeting i ∩ quote i → gamma i ≤
      μ[(assent i).indicator (1 : Ω → ℝ) | ma i] ω)
    {outcome : Set Ω} (hout : MeasurableSet[mΩ] outcome)
    (himplemented : ∀ i, meeting i ∩ quote i ∩ assent i ⊆ outcome) :
    ∀ᵐ ω ∂μ, (∑ i, rho i * Q i * gamma i) ≤
      μ[outcome.indicator (1 : Ω → ℝ) | past] ω := by
  classical
  let E := fun i ↦ meeting i ∩ quote i ∩ assent i
  have hm (i : ι) : MeasurableSet[mΩ] (E i) := ((hqsub i _ (he i)).inter (hq i)).inter (ha i)
  have hi (i : ι) : Integrable ((E i).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hm i)
  have hpoint : (∑ i, (E i).indicator (1 : Ω → ℝ)) ≤ᵐ[μ]
      outcome.indicator (1 : Ω → ℝ) := by
    apply Filter.Eventually.of_forall
    intro ω
    by_cases hex : ∃ i, ω ∈ E i
    · obtain ⟨i,hi⟩ := hex
      have hzero (j : ι) (hj : j ≠ i) : ω ∉ E j := by
        intro hh
        exact Set.disjoint_left.mp (hdisj hj) hh.1 hi.1
      have houtω := himplemented i hi
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ indicator_of_notMem (hzero j hj) _)
        (by simp)]
      simp [hi, houtω]
    · have hz : ∀ i, ω ∉ E i := fun i hh ↦ hex ⟨i,hh⟩
      simp only [Finset.sum_apply, indicator_of_notMem (hz _), Finset.sum_const_zero]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hlast := condExp_mono (m := past) (integrable_finsetSum' _ (fun i _ ↦ hi i))
    ((integrable_const _).indicator hout) hpoint
  have hsum := condExp_finsetSum (μ := μ) (s := Finset.univ) (fun i _ ↦ hi i) past
  have hfirst (i : ι) : ∀ᵐ ω ∂μ, rho i * Q i * gamma i ≤
      μ[(E i).indicator (1 : Ω → ℝ) | past] ω := by
    have h1 := conditional_stage_tower (mΩ := mΩ) past (mq i) (hpq i) (hqsub i) (he i) (hq i) (hql i)
    have h2 := conditional_stage_tower (mΩ := mΩ) past (ma i) (hpa i) (hasub i) (heq i) (ha i) (hal i)
    filter_upwards [hr i, h1, h2] with ω hrω h1ω h2ω
    calc
      _ ≤ (Q i * μ[(meeting i).indicator (1 : Ω → ℝ) | past] ω) * gamma i := by
        nlinarith [mul_le_mul_of_nonneg_left hrω (hQ i), hg i]
      _ ≤ μ[(meeting i ∩ quote i).indicator (1 : Ω → ℝ) | past] ω * gamma i :=
        mul_le_mul_of_nonneg_right h1ω (hg i)
      _ ≤ _ := by simpa only [mul_comm] using h2ω
  filter_upwards [ae_all_iff.mpr hfirst, hlast, hsum] with ω hf hl hs
  calc
    _ ≤ ∑ i, μ[(E i).indicator (1 : Ω → ℝ) | past] ω := Finset.sum_le_sum (fun i _ ↦ hf i)
    _ = _ := by simpa only [Finset.sum_apply] using hs.symm
    _ ≤ _ := hl

end
end MindFormal.A595Trade

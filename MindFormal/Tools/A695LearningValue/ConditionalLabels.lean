import MindFormal.Tools.A695LearningValue.PriceStatistics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.ConditionalLabels
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω L : Type*} [mΩ : MeasurableSpace Ω] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A label probability is conditional on the shared training information,
not on any future winner or probe excursion. -/
def raw (past : MeasurableSpace Ω) (label : Ω → L) (i : L) : Ω → ℝ :=
  μ[({ω | label ω=i}).indicator (fun _ : Ω ↦ (1:ℝ)) | past]

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
  [IsProbabilityMeasure μ] in
theorem raw_integrable (past : MeasurableSpace Ω) (label : Ω → L) (i : L) :
    Integrable (raw (mΩ := mΩ) (μ := μ) past label i) μ := integrable_condExp

theorem raw_total (past : MeasurableSpace Ω) (hm : past ≤ mΩ) (label : Ω → L)
    (hl : Measurable[mΩ] label) :
    ∀ᵐ ω ∂μ, (∀ i, 0 ≤ raw (mΩ := mΩ) (μ := μ) past label i ω) ∧
      ∑ i, raw (mΩ := mΩ) (μ := μ) past label i ω=1 := by
  have hi (i : L) : Integrable ({ω | label ω=i}.indicator (fun _ : Ω ↦ (1:ℝ))) μ :=
    (integrable_const _).indicator (hl (measurableSet_singleton i))
  have hn : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ raw (mΩ := mΩ) (μ := μ) past label i ω := by
    rw [ae_all_iff]
    intro i
    apply condExp_nonneg
    exact Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg
      (fun _ _ ↦ by norm_num : ∀ x ∈ {ω | label ω=i}, (0:ℝ) ≤ (1:ℝ)) _
  have hsum : (fun ω ↦ ∑ i, ({z | label z=i}).indicator (fun _ : Ω ↦ (1:ℝ)) ω)=
      (fun _ : Ω ↦ (1:ℝ)) := by
    funext ω
    simp only [Set.indicator_apply]
    simp
  have hs := condExp_finsetSum (μ := μ) (s := Finset.univ) (fun i _ ↦ hi i) past
  have hsum' : (∑ i, ({z | label z=i}).indicator (fun _ : Ω ↦ (1:ℝ)))=(fun _ : Ω ↦ (1:ℝ)) := by
    ext ω
    simpa only [Finset.sum_apply] using congrFun hsum ω
  rw [hsum'] at hs
  rw [show (fun _ : Ω ↦ (1:ℝ))=(fun _ ↦ (1:ℝ)) from rfl,condExp_const hm] at hs
  filter_upwards [hn,hs] with ω hω he
  exact ⟨hω,by simpa only [Finset.sum_apply,raw] using he.symm⟩

def law (past : MeasurableSpace Ω) (label : Ω → L) (fallback : L) (ω : Ω) : PriceStatistics.Law L :=
  if h : (∀ i, 0 ≤ raw (mΩ := mΩ) (μ := μ) past label i ω) ∧
      ∑ i, raw (mΩ := mΩ) (μ := μ) past label i ω=1 then
    ⟨fun i ↦ raw (mΩ := mΩ) (μ := μ) past label i ω,h.1,h.2⟩
  else ⟨fun i ↦ if i=fallback then 1 else 0,by intro i; split_ifs <;> norm_num,by simp⟩

theorem law_eq_raw (past : MeasurableSpace Ω) (hm : past ≤ mΩ) (label : Ω → L)
    (hl : Measurable[mΩ] label) (fallback : L) :
    ∀ᵐ ω ∂μ, ∀ i,
      (law (mΩ := mΩ) (μ := μ) past label fallback ω).mass i=
        raw (mΩ := mΩ) (μ := μ) past label i ω := by
  filter_upwards [raw_total (mΩ := mΩ) (μ := μ) past hm label hl] with ω hω
  intro i
  simp only [law,dite_eq_left hω]

omit [Fintype L] in
/-- Integral inequalities on every past-measurable subevent give the
pointwise conditional chance on the seed. This is the measure-theoretic
step that prevents conditioning the training event on future success. -/
theorem raw_lower_on_seed (past : MeasurableSpace Ω) (hm : past ≤ mΩ)
    (label : Ω → L) (hl : Measurable[mΩ] label) (i : L)
    (seed : Set Ω) (hs : MeasurableSet[past] seed) (p : ℝ)
    (hchance : ∀ A, MeasurableSet[past] A → A ⊆ seed →
      p * μ.real A ≤ μ.real (A ∩ {ω | label ω=i})) :
    ∀ᵐ ω ∂μ, ω ∈ seed → p ≤ raw (mΩ := mΩ) (μ := μ) past label i ω := by
  have hlabel : MeasurableSet[mΩ] {ω | label ω=i} := hl (measurableSet_singleton i)
  let f : Ω → ℝ := seed.indicator (fun _ ↦ p)
  let g : Ω → ℝ := seed.indicator (raw (mΩ := mΩ) (μ := μ) past label i)
  have hfi : Integrable f μ := (integrable_const _).indicator (hm _ hs)
  have hgi : Integrable g μ := (raw_integrable (mΩ := mΩ) (μ := μ) past label i).indicator (hm _ hs)
  have hfmeas : StronglyMeasurable[past] f := stronglyMeasurable_const.indicator hs
  have hgmeas : StronglyMeasurable[past] g := stronglyMeasurable_condExp.indicator hs
  have hfit : Integrable f (μ.trim hm) := Integrable.trim hm hfi hfmeas
  have hgit : Integrable g (μ.trim hm) := Integrable.trim hm hgi hgmeas
  have hb : f ≤ᵐ[μ.trim hm] g := by
    apply ae_le_of_forall_setIntegral_le hfit hgit
    intro A hA _
    rw [← setIntegral_trim hm hfmeas hA,← setIntegral_trim hm hgmeas hA]
    change (∫ ω in A, seed.indicator (fun _ ↦ p) ω ∂μ) ≤
      ∫ ω in A, seed.indicator (raw (mΩ := mΩ) (μ := μ) past label i) ω ∂μ
    rw [setIntegral_indicator (hm _ hs),setIntegral_indicator (hm _ hs)]
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    rw [show (∫ ω in A ∩ seed, raw (mΩ := mΩ) (μ := μ) past label i ω ∂μ)=
        μ.real ((A ∩ seed) ∩ {ω | label ω=i}) from by
      unfold raw
      rw [setIntegral_condExp hm ((integrable_const _).indicator
        hlabel) (hA.inter hs),setIntegral_indicator hlabel]
      simp]
    exact hchance (A ∩ seed) (hA.inter hs) inter_subset_right
  have hb' : f ≤ᵐ[μ] g := ae_of_ae_trim hm hb
  filter_upwards [hb'] with ω hω hseed
  simpa only [f,g,Set.indicator_of_mem hseed] using hω

end
end MindFormal.A695LearningValue.ConditionalLabels

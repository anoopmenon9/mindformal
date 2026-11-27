import MindFormal.Tools.BinaryInformation
import MindFormal.Tools.A617Market.TwoBits

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open Page (totalVariation totalVariation_attained densityDecision densityDecision_measurable)
attribute [local instance] Classical.decEq Classical.propDecidable

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

theorem totalVariation_nonnegative (P Q : Measure S)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : 0 ≤ totalVariation P Q :=
  (show |P.real ∅-Q.real ∅|=0 by simp).symm ▸ (totalVariation_attained P Q).2 ∅ MeasurableSet.empty

theorem totalVariation_triangle (P Q R : Measure S)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    totalVariation P R ≤ totalVariation P Q+totalVariation Q R := by
  let A := densityDecision P R
  have ha := densityDecision_measurable P R
  rw [(totalVariation_attained P R).1]
  have h₁ := (totalVariation_attained P Q).2 A ha
  have h₂ := (totalVariation_attained Q R).2 A ha
  apply (le_abs_self _).trans
  rw [abs_sub_comm (R.real A)]
  exact (abs_sub_le (P.real A) (Q.real A) (R.real A)).trans (add_le_add h₁ h₂)

/-- Bounded randomized tests obey the same TV allowance as events. -/
theorem test_difference_le (P Q : Measure S)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : S → ℝ) (hf : Measurable f) (h0 : ∀ s,0 ≤ f s) (h1 : ∀ s,f s ≤ 1) :
    (∫ s,f s ∂Q)-(∫ s,f s ∂P) ≤ totalVariation P Q := by
  let ρ := P+Q
  have hP : P ≪ ρ := (show P ≤ P from le_rfl).absolutelyContinuous.add_right Q
  have hQ : Q ≪ ρ := (show Q ≤ Q from le_rfl).absolutelyContinuous.add_right' P
  let p := fun s ↦ (P.rnDeriv ρ s).toReal
  let q := fun s ↦ (Q.rnDeriv ρ s).toReal
  let A := {s | p s < q s}
  have hp : Measurable p := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hq : Measurable q := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hA : MeasurableSet A := measurableSet_lt hp hq
  have hif (M : Measure S) [IsProbabilityMeasure M] : Integrable f M :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (h0 s)]; exact h1 s)
  have hpf : Integrable (fun s ↦ p s*f s) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hP).mpr (hif P)
  have hqf : Integrable (fun s ↦ q s*f s) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hQ).mpr (hif Q)
  have hpi : Integrable (A.indicator p) ρ := Measure.integrable_toReal_rnDeriv.indicator hA
  have hqi : Integrable (A.indicator q) ρ := Measure.integrable_toReal_rnDeriv.indicator hA
  have hle : (∫ s,q s*f s-p s*f s ∂ρ) ≤
      ∫ s,A.indicator q s-A.indicator p s ∂ρ := by
    apply integral_mono (hqf.sub hpf) (hqi.sub hpi)
    intro s
    simp only [Pi.sub_apply]
    by_cases hs : s ∈ A
    · simp only [indicator_of_mem hs]
      have hs' : p s < q s := hs
      nlinarith [h1 s]
    · simp only [indicator_of_notMem hs]
      have hs' : q s ≤ p s := le_of_not_gt hs
      nlinarith [h0 s]
  have hP_A : (∫ s,A.indicator p s ∂ρ)=P.real A := by
    calc
      _ = ∫ s,p s*A.indicator (fun _ ↦ (1:ℝ)) s ∂ρ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun s ↦ by by_cases hs : s ∈ A <;> simp [hs]
      _ = ∫ s,A.indicator (fun _ ↦ (1:ℝ)) s ∂P := integral_toReal_rnDeriv_mul hP
      _ = _ := integral_indicator_one hA
  have hQ_A : (∫ s,A.indicator q s ∂ρ)=Q.real A := by
    calc
      _ = ∫ s,q s*A.indicator (fun _ ↦ (1:ℝ)) s ∂ρ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun s ↦ by by_cases hs : s ∈ A <;> simp [hs]
      _ = ∫ s,A.indicator (fun _ ↦ (1:ℝ)) s ∂Q := integral_toReal_rnDeriv_mul hQ
      _ = _ := integral_indicator_one hA
  rw [integral_sub hqf hpf,integral_sub hqi hpi,hP_A,hQ_A,
    integral_toReal_rnDeriv_mul hP,integral_toReal_rnDeriv_mul hQ] at hle
  exact hle.trans ((le_abs_self _).trans (by
    rw [abs_sub_comm]
    exact (totalVariation_attained P Q).2 A hA))

theorem test_abs_difference_le (P Q : Measure S)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : S → ℝ) (hf : Measurable f) (h0 : ∀ s,0 ≤ f s) (h1 : ∀ s,f s ≤ 1) :
    |(∫ s,f s ∂P)-(∫ s,f s ∂Q)| ≤ totalVariation P Q := by
  apply abs_le.mpr
  constructor
  · have h := test_difference_le P Q f hf h0 h1
    linarith
  · have h := test_difference_le Q P f hf h0 h1
    have he : totalVariation Q P=totalVariation P Q := by
      unfold totalVariation
      congr 1
      ext r
      simp only [abs_sub_comm]
    rw [he] at h
    exact h

/-- Event probabilities of the actual randomized response channel. -/
theorem channel_event (P : Measure S) [IsProbabilityMeasure P]
    (K : Kernel S T) [IsMarkovKernel K] {A : Set T} (hA : MeasurableSet A) :
    (K ∘ₘ P).real A=∫ s,(K s).real A ∂P := by
  rw [measureReal_def,Measure.bind_apply hA K.aemeasurable]
  symm
  exact integral_toReal (K.measurable_coe hA).aemeasurable
    (Filter.Eventually.of_forall fun s ↦ measure_lt_top (K s) A)

/-- Data processing for arbitrary measurable record and response spaces. -/
theorem channel_tv (P Q : Measure S)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel S T) [IsMarkovKernel K] :
    totalVariation (K ∘ₘ P) (K ∘ₘ Q) ≤ totalVariation P Q := by
  let A := densityDecision (K ∘ₘ P) (K ∘ₘ Q)
  have ha := densityDecision_measurable (K ∘ₘ P) (K ∘ₘ Q)
  rw [(totalVariation_attained (K ∘ₘ P) (K ∘ₘ Q)).1,
    channel_event Q K ha,channel_event P K ha]
  apply test_difference_le P Q _ (K.measurable_coe ha).ennreal_toReal
    (fun _ ↦ measureReal_nonneg)
  intro s
  simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
    (prob_le_one (μ := K s) (s := A))

/-- The complete record-only response cannot match both direct responses
more closely than half their separation after the record allowance. -/
theorem response_matching_lower (Z₀ Z₁ : Measure S) (D₀ D₁ : Measure T)
    [IsProbabilityMeasure Z₀] [IsProbabilityMeasure Z₁]
    [IsProbabilityMeasure D₀] [IsProbabilityMeasure D₁]
    (K : Kernel S T) [IsMarkovKernel K] (ε : ℝ)
    (hε : totalVariation Z₀ Z₁ ≤ ε) :
    max (0:ℝ) (totalVariation D₀ D₁-ε)/2 ≤
      max (totalVariation D₀ (K ∘ₘ Z₀)) (totalVariation (K ∘ₘ Z₁) D₁) := by
  have ht := totalVariation_triangle D₀ (K ∘ₘ Z₀) D₁
  have ht' := totalVariation_triangle (K ∘ₘ Z₀) (K ∘ₘ Z₁) D₁
  have hc := (channel_tv Z₀ Z₁ K).trans hε
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply max_le
  · have h := totalVariation_nonnegative D₀ (K ∘ₘ Z₀)
    nlinarith [le_max_left (totalVariation D₀ (K ∘ₘ Z₀)) (totalVariation (K ∘ₘ Z₁) D₁)]
  · linarith [le_max_left (totalVariation D₀ (K ∘ₘ Z₀)) (totalVariation (K ∘ₘ Z₁) D₁),
      le_max_right (totalVariation D₀ (K ∘ₘ Z₀)) (totalVariation (K ∘ₘ Z₁) D₁)]

/-- Any anonymous count-only record channel, on an arbitrary measurable
space, has owner-bit squared-error risk at least 1/8. -/
theorem anonymous_bits_risk (R₀ R₁ R₂ : Measure T)
    [IsProbabilityMeasure R₀] [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂]
    (g : T → ℝ) (h₀ : Integrable (fun z ↦ (g z)^2) R₀)
    (h₁ : Integrable (fun z ↦ (g z)^2) R₁)
    (h₁' : Integrable (fun z ↦ (1-g z)^2) R₁)
    (h₂ : Integrable (fun z ↦ (1-g z)^2) R₂) :
    (1/8:ℝ) ≤ ((∫ z,(g z)^2 ∂ R₀)+(∫ z,(g z)^2 ∂ R₁)+
      (∫ z,(1-g z)^2 ∂ R₁)+(∫ z,(1-g z)^2 ∂ R₂))/4 := by
  have hz₀ := integral_mono (integrable_const (μ:=R₀) (0:ℝ)) h₀ (fun z ↦ sq_nonneg (g z))
  have hz₂ := integral_mono (integrable_const (μ:=R₂) (0:ℝ)) h₂ (fun z ↦ sq_nonneg (1-g z))
  simp only [integral_zero] at hz₀ hz₂
  have hm : (1/2:ℝ) ≤ (∫ z,(g z)^2 ∂ R₁)+(∫ z,(1-g z)^2 ∂ R₁) := by
    calc
      _ = ∫ _ : T,(1/2:ℝ) ∂ R₁ := by simp
      _ ≤ ∫ z,(g z)^2+(1-g z)^2 ∂ R₁ := by
        apply integral_mono (integrable_const _) (h₁.add h₁')
        intro z
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (g z-1/2)]
      _ = _ := integral_add h₁ h₁'
  linarith

end
end MindFormal.A617Market

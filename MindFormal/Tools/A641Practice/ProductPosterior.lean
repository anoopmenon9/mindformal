import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def recordBoxes (r : ι → MeasurableSpace Ω) : Set (Set Ω) :=
  {s | ∃ A : ι → Set Ω,(∀ i,MeasurableSet[r i] (A i)) ∧ s=⋂ i,A i}

omit m₀ in
theorem recordBoxes_pi (r : ι → MeasurableSpace Ω) : IsPiSystem (recordBoxes r) := by
  rintro s ⟨A,hA,rfl⟩ t ⟨B,hB,rfl⟩ _
  refine ⟨fun i ↦ A i∩B i,fun i ↦ (hA i).inter (hB i),?_⟩
  ext ω
  simp only [mem_inter_iff,mem_iInter]
  exact forall_and.symm

omit m₀ in
theorem recordBoxes_univ (r : ι → MeasurableSpace Ω) : univ∈recordBoxes r :=
  ⟨fun _ ↦ univ,fun _ ↦ MeasurableSet.univ,by simp⟩

omit m₀ in
theorem recordBoxes_generate [Finite ι] (r : ι → MeasurableSpace Ω) :
    (⨆ i,r i)=MeasurableSpace.generateFrom (recordBoxes r) := by
  classical
  apply le_antisymm
  · refine iSup_le (fun i s hs ↦ MeasurableSpace.measurableSet_generateFrom ?_)
    refine ⟨fun j ↦ if j=i then s else univ,?_,?_⟩
    · intro j
      dsimp only
      split_ifs with h
      · subst j;exact hs
      · exact MeasurableSet.univ
    · ext ω
      simp only [mem_iInter,mem_ite_univ_right]
      exact ⟨fun h _ _ ↦ h,fun h ↦ h i rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨A,hA,rfl⟩
    exact MeasurableSet.iInter (fun i ↦ (le_iSup r i) (A i) (hA i))

/-- Equality of integrals on generating record rectangles extends to every
record event. The variables may be signed: a common shift turns their
integrable densities into finite positive measures. -/
theorem setIntegral_eq_of_recordBoxes [Finite ι] {r : ι → MeasurableSpace Ω}
    (hr : ∀ i,r i≤m₀) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn : ∀ ω,-1≤f ω) (hgn : ∀ ω,-1≤g ω)
    (hrect : ∀ s∈recordBoxes r,∫ ω in s,f ω ∂μ=∫ ω in s,g ω ∂μ) :
    ∀ s,MeasurableSet[⨆ i,r i] s → ∫ ω in s,f ω ∂μ=∫ ω in s,g ω ∂μ := by
  let m := ⨆ i,r i
  have hm : m≤m₀ := iSup_le hr
  let F := fun ω ↦ f ω+1
  let G := fun ω ↦ g ω+1
  have hF : Integrable F μ := hf.add (integrable_const 1)
  have hG : Integrable G μ := hg.add (integrable_const 1)
  have hFn : ∀ ω,0≤F ω := fun ω ↦ by dsimp only [F];linarith [hfn ω]
  have hGn : ∀ ω,0≤G ω := fun ω ↦ by dsimp only [G];linarith [hgn ω]
  let ν := (μ.withDensity (fun ω ↦ ENNReal.ofReal (F ω))).trim hm
  let ξ := (μ.withDensity (fun ω ↦ ENNReal.ofReal (G ω))).trim hm
  have : IsFiniteMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (F ω))) :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall hFn)]
      exact ENNReal.ofReal_ne_top)
  have hν (s : Set Ω) (hs : MeasurableSet[m] s) :
      ν s=ENNReal.ofReal (∫ ω in s,F ω ∂μ) := by
    dsimp only [ν]
    rw [trim_measurableSet_eq hm hs,withDensity_apply _ (hm s hs)]
    exact (ofReal_integral_eq_lintegral_ofReal hF.integrableOn
      (Filter.Eventually.of_forall hFn)).symm
  have hξ (s : Set Ω) (hs : MeasurableSet[m] s) :
      ξ s=ENNReal.ofReal (∫ ω in s,G ω ∂μ) := by
    dsimp only [ξ]
    rw [trim_measurableSet_eq hm hs,withDensity_apply _ (hm s hs)]
    exact (ofReal_integral_eq_lintegral_ofReal hG.integrableOn
      (Filter.Eventually.of_forall hGn)).symm
  have hFG (s : Set Ω) (hs : MeasurableSet[m] s)
      (he : ∫ ω in s,f ω ∂μ=∫ ω in s,g ω ∂μ) : ν s=ξ s := by
    rw [hν s hs,hξ s hs]
    congr 1
    simp only [F,G]
    rw [integral_add hf.integrableOn (integrable_const 1),
      integral_add hg.integrableOn (integrable_const 1),he]
  have he : ν=ξ := ext_of_generate_finite (recordBoxes r) (recordBoxes_generate r)
    (recordBoxes_pi r) (fun s hs ↦ hFG s (by
      change MeasurableSet[⨆ i,r i] s
      rw [recordBoxes_generate r]
      exact MeasurableSpace.measurableSet_generateFrom hs) (hrect s hs))
    (hFG univ MeasurableSet.univ (hrect univ (recordBoxes_univ r)))
  intro s hs
  have he' := congrArg (fun η : @Measure Ω m ↦ η s) he
  rw [hν s hs,hξ s hs] at he'
  have hFn' : 0≤∫ ω in s,F ω ∂μ := MeasureTheory.integral_nonneg hFn
  have hGn' : 0≤∫ ω in s,G ω ∂μ := MeasureTheory.integral_nonneg hGn
  have he'' := congrArg ENNReal.toReal he'
  rw [ENNReal.toReal_ofReal hFn',ENNReal.toReal_ofReal hGn'] at he''
  dsimp only [F,G] at he''
  rw [integral_add hf.integrableOn (integrable_const 1),
    integral_add hg.integrableOn (integrable_const 1)] at he''
  linarith

theorem integrable_bounded_one {f : Ω → ℝ} (hf : StronglyMeasurable f)
    (hb : ∀ ω,|f ω|≤1) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)

omit m₀ in
theorem prod_bounded_one [Fintype ι] (f : ι → Ω → ℝ) (hf : ∀ i ω,|f i ω|≤1) (ω : Ω) :
    |∏ i,f i ω|≤1 := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i : ι,(1:ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hf i ω)
    _ = 1 := by simp

/-- Independent complete per-factor channels imply the product posterior.
Only local channel calibration is supplied; calibration of the full record
and target is proved by independence and a generating rectangle argument. -/
theorem product_posterior [Fintype ι] {s r : ι → MeasurableSpace Ω} (hs : ∀ i,s i≤m₀)
    (hr : ∀ i,r i≤s i) (hind : iIndep s μ) (X P : ι → Ω → ℝ)
    (hX : ∀ i,StronglyMeasurable[s i] (X i))
    (hP : ∀ i,StronglyMeasurable[r i] (P i))
    (hXb : ∀ i ω,|X i ω|≤1) (hPb : ∀ i ω,|P i ω|≤1)
    (hcal : ∀ i,P i=ᵐ[μ] μ[X i|r i]) :
    (fun ω ↦ ∏ i,P i ω)=ᵐ[μ] μ[(fun ω ↦ ∏ i,X i ω)|⨆ i,r i] := by
  have hr₀ : ∀ i,r i≤m₀ := fun i ↦ (hr i).trans (hs i)
  have hXm i : StronglyMeasurable (X i) := (hX i).mono (hs i)
  have hPm i : StronglyMeasurable (P i) := (hP i).mono (hr₀ i)
  have hXi i : Integrable (X i) μ := integrable_bounded_one (hXm i) (hXb i)
  have hPi i : Integrable (P i) μ := integrable_bounded_one (hPm i) (hPb i)
  have hY : Integrable (fun ω ↦ ∏ i,X i ω) μ :=
    integrable_bounded_one (Finset.stronglyMeasurable_fun_prod _ (fun i _ ↦ hXm i)) (prod_bounded_one X hXb)
  have hQ : Integrable (fun ω ↦ ∏ i,P i ω) μ :=
    integrable_bounded_one (Finset.stronglyMeasurable_fun_prod _ (fun i _ ↦ hPm i)) (prod_bounded_one P hPb)
  have hrect : ∀ S∈recordBoxes r,∫ ω in S,∏ i,P i ω ∂μ=∫ ω in S,∏ i,X i ω ∂μ := by
    rintro S ⟨A,hA,rfl⟩
    have hfactor (F : ι → Ω → ℝ) (hF : ∀ i,StronglyMeasurable[s i] (F i)) :
        (∫ ω in ⋂ i,A i,∏ i,F i ω ∂μ)=∏ i,∫ ω in A i,F i ω ∂μ := by
      have hFm i : StronglyMeasurable[s i] ((A i).indicator (F i)) :=
        (hF i).indicator ((hr i) (A i) (hA i))
      have hFI : iIndepFun (fun i ↦ (A i).indicator (F i)) μ :=
        (iIndepFun_iff_iIndep _ _ _).mpr (iIndep_of_iIndep_of_le hind
          (fun i ↦ (hFm i).measurable.comap_le))
      rw [← integral_indicator (MeasurableSet.iInter (fun i ↦ (hr₀ i) (A i) (hA i)))]
      have he : (⋂ i,A i).indicator (fun ω ↦ ∏ i,F i ω)=
          (fun ω ↦ ∏ i,(A i).indicator (F i) ω) := by
        funext ω
        by_cases h : ∀ i,ω∈A i
        · simp [h]
        · obtain ⟨i,hi⟩ := not_forall.mp h
          rw [indicator_of_notMem (by simpa only [mem_iInter] using h)]
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
      rw [he,hFI.integral_fun_prod_eq_prod_integral
        (fun i ↦ ((hFm i).mono (hs i)).aestronglyMeasurable)]
      simp only [integral_indicator ((hr₀ _) _ (hA _))]
    rw [hfactor P (fun i ↦ (hP i).mono (hr i)),hfactor X hX]
    apply Finset.prod_congr rfl
    intro i _
    rw [integral_congr_ae (hcal i).restrict, setIntegral_condExp (hr₀ i) (hXi i) (hA i)]
  have hall := setIntegral_eq_of_recordBoxes hr₀ hQ hY
    (fun ω ↦ (abs_le.mp (prod_bounded_one P hPb ω)).1)
    (fun ω ↦ (abs_le.mp (prod_bounded_one X hXb ω)).1) hrect
  apply ae_eq_condExp_of_forall_setIntegral_eq (iSup_le hr₀) hY
    (fun _ _ _ ↦ hQ.integrableOn) (fun S hS _ ↦ hall S hS)
  exact (Finset.stronglyMeasurable_fun_prod _ (fun i _ ↦ (hP i).mono (le_iSup r i))).aestronglyMeasurable

end
end MindFormal.A641Practice

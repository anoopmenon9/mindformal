import MindFormal.Tools.A630EncounterLaws.ComponentChoice

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix A617Market
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

theorem linear_winner_measurableSet {L C : Type*} [Finite L] [Fintype C]
    [Nonempty C] [LinearOrder C] (F : C → StrongDual ℝ (EuclideanSpace ℝ L)) (a : C) :
    MeasurableSet {x | Quantal.winner (fun c ↦ F c x)=a} := by
  let : MeasurableSpace C := ⊤
  have hm : Measurable (fun x : EuclideanSpace ℝ L ↦ fun c ↦ F c x) := by fun_prop
  have hh := (Quantal.winner_measurable (0:C→ℝ)).comp hm
  change Measurable (fun x : EuclideanSpace ℝ L ↦
    Quantal.winner (fun c ↦ (0 : C→ℝ) c+F c x)) at hh
  have hh' := hh (measurableSet_singleton a)
  simp only [Pi.zero_apply,zero_add] at hh'
  convert hh' using 1
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff]

theorem independent_score_probability {L C : Type*} [Fintype L] [Fintype C]
    [Nonempty C] [LinearOrder C] (r : C → L → ℝ) (m : EuclideanSpace ℝ L)
    {S : Matrix L L ℝ} (hS : S.PosSemidef) {σ : ℝ≥0} (hs : 0<σ)
    (diagonal : ∀ a b,(∑ i,∑ j,r a i*r b j*S i j)=if a=b then (σ:ℝ)^2 else 0)
    (a : C) :
    (multivariateGaussian m S).real {x | Quantal.winner (fun c ↦ modeRead (r c) x)=a}=
      ∫ z : ℝ,gaussianPDFReal 0 1 z*∏ b : {b : C // b≠a},normalCDF (z+
        ((∑ i,r a i*m i)-(∑ i,r b i*m i))/(σ:ℝ)) := by
  have hc := independent_read_choice r m hS hs diagonal a
  rw [← hc]
  unfold Quantal.response
  let : MeasurableSpace C := ⊤
  have hw : MeasurableSet {e : C→ℝ | Quantal.winner (fun d ↦ (∑ i,r d i*m i)+e d)=a} :=
    Quantal.winner_measurable _ (measurableSet_singleton a)
  rw [← (hasLaw_map (P:=multivariateGaussian m S) (by fun_prop : AEMeasurable
    (fun x c ↦ modeRead (r c) x-∑ i,r c i*m i) (multivariateGaussian m S))).measureReal_eq hw]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,add_sub_cancel]

namespace ComponentModes
variable {I : Type*} [Fintype I] {H C : I → Type*}
  [∀ i,Fintype (H i)] [∀ i,Fintype (C i)] [∀ i,Nonempty (C i)]

omit [Fintype I] in
theorem variance_nonnegative (P : ∀ i,H i → ScalarReference) (w : ∀ i,H i → ℝ) (i : I) :
    0≤variance (C:=C) P w i := by
  apply Finset.sum_nonneg
  intro h _
  have hp := mul_nonneg (sq_nonneg (w i h))
    (contrastVariance_positive P (⟨i,(h,Classical.arbitrary (C i))⟩ : Index H C)).le
  simpa only [contrastVariance,mul_div_assoc] using hp

theorem component_choice [∀ i,LinearOrder (C i)]
    (P : ∀ i,H i → ScalarReference) (U : ∀ i,H i → C i → ℝ)
    (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (c₀ : ∀ i,C i) (hb : ∀ i h,b i h (c₀ i)=uniformVector)
    (i : I) (positive : 0<variance (C:=C) P w i) (a : C i) :
    (multivariateGaussian (target P b U)
      (retainedCov (retention P c₀) (blankCovariance P))).real
        {x | Quantal.winner (fun d ↦ read b w i d x)=a}=
      ∫ z : ℝ,gaussianPDFReal 0 1 z*∏ d : {d : C i // d≠a},normalCDF (z+
        (mean P w U i a-mean P w U i d)/Real.sqrt (variance (C:=C) P w i)) := by
  let m := target P b U
  let T := diagonal (contrastVariance (C:=C) P)
  let σ : ℝ≥0 := ⟨Real.sqrt (variance (C:=C) P w i),Real.sqrt_nonneg _⟩
  have hs : 0<σ := Real.sqrt_pos.mpr positive
  have hσ : (σ:ℝ)^2=variance (C:=C) P w i := by
    change (Real.sqrt (variance (C:=C) P w i))^2=_
    exact Real.sq_sqrt positive.le
  have hT : T.PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun l ↦ (contrastVariance_positive P l).le)
  have he := erased_component_law P c₀ m
  have hset := linear_winner_measurableSet (read b w i) a
  have event (ν : Measure (EuclideanSpace ℝ (Index H C))) :
      ν.real {x | Quantal.winner (fun d ↦ read b w i d x)=a}=
      (ν.map (modeScale (commonMask c₀))).real
        {x | Quantal.winner (fun d ↦ read b w i d x)=a} := by
    have hh :=
      (hasLaw_map (P:=ν) (modeScale (commonMask c₀)).measurable.aemeasurable).measureReal_eq hset
    simpa only [Set.preimage_ofPred_eq,winner_erased b w c₀ hb] using hh
  rw [event,he,← event]
  have hc := independent_score_probability (coefficient b w i) m hT hs (by
    intro a d
    have hd := coefficient_covariance b w P i a d
    rw [hσ]
    exact hd) a
  have hm (d : C i) : (∑ l,coefficient b w i d l*m l)=mean P w U i d+offset P w U i := by
    rw [← modeRead_apply,← read_eq_modeRead]
    exact read_target P b w U i d
  simp_rw [hm,add_sub_add_right_eq_sub] at hc
  simp_rw [← read_eq_modeRead] at hc
  exact hc

omit [∀ i,Nonempty (C i)] in
theorem coefficient_cross_covariance
    (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (P : ∀ i,H i → ScalarReference)
    (i j : I) (hij : i≠j) (a : C i) (d : C j) :
    (∑ l,∑ k,coefficient b w i a l*coefficient b w j d k*
      diagonal (contrastVariance (C:=C) P) l k)=0 := by
  have hd := readCov_diagonal (coefficient b w i a) (coefficient b w j d)
    (contrastVariance (C:=C) P)
  calc
    _ = ∑ l,coefficient b w i a l*coefficient b w j d l*
        contrastVariance (C:=C) P l := by
      convert hd using 1
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      by_cases hlk : l=k <;> simp [Matrix.diagonal,hlk]
    _ = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨q,h,c⟩ _
      by_cases hqi : q=i
      · subst q
        rw [coefficient_other b w j i d h c (Ne.symm hij)]
        ring
      · rw [coefficient_other b w i q a h c (Ne.symm hqi)]
        ring

theorem component_product [∀ i,LinearOrder (C i)]
    (P : ∀ i,H i → ScalarReference) (U : ∀ i,H i → C i → ℝ)
    (b : ∀ i,H i → OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (w : ∀ i,H i → ℝ) (c₀ : ∀ i,C i) (hb : ∀ i h,b i h (c₀ i)=uniformVector)
    (positive : ∀ i,0<variance (C:=C) P w i) (a : ∀ i,C i) :
    (multivariateGaussian (target P b U)
      (retainedCov (retention P c₀) (blankCovariance P))).real
        {x | ∀ i,Quantal.winner (fun d ↦ read b w i d x)=a i}=
      ∏ i,∫ z : ℝ,gaussianPDFReal 0 1 z*∏ d : {d : C i // d≠a i},normalCDF (z+
        (mean P w U i (a i)-mean P w U i d)/Real.sqrt (variance (C:=C) P w i)) := by
  let m := target P b U
  let S := retainedCov (retention P c₀) (blankCovariance P)
  let T := diagonal (contrastVariance (C:=C) P)
  let γ := multivariateGaussian m T
  have hT : T.PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun l ↦ (contrastVariance_positive P l).le)
  let R : EuclideanSpace ℝ (Index H C) →L[ℝ] (∀ i,C i → ℝ) :=
    ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.pi (read b w i))
  have hG : HasGaussianLaw (fun x i d ↦ read b w i d x) γ :=
    IsGaussian.hasGaussianLaw_id.map_fun R
  have hi : iIndepFun (fun i x d ↦ read b w i d x) γ :=
    hG.iIndepFun_of_covariance_eval (by
      intro i j hij d e
      change cov[read b w i d,read b w j e;multivariateGaussian m T]=0
      rw [read_eq_modeRead,read_eq_modeRead]
      exact (modeRead_covariance _ _ m hT).trans
        (coefficient_cross_covariance b w P i j hij d e))
  let E := fun i ↦ {x : EuclideanSpace ℝ (Index H C) |
    Quantal.winner (fun d ↦ read b w i d x)=a i}
  have hE (i : I) : MeasurableSet (E i) := linear_winner_measurableSet (read b w i) (a i)
  have hs (i : I) : MeasurableSet[(inferInstance : MeasurableSpace (C i→ℝ)).comap
      (fun x : EuclideanSpace ℝ (Index H C) ↦ fun d ↦ read b w i d x)] (E i) := by
    let : MeasurableSpace (C i) := ⊤
    have hh := Quantal.winner_measurable (0:C i→ℝ) (measurableSet_singleton (a i))
    refine ⟨{v : C i→ℝ | Quantal.winner v=a i},?_,rfl⟩
    simp only [Pi.zero_apply,zero_add] at hh
    convert hh using 1
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff]
  have hp : γ.real {x | ∀ i,Quantal.winner (fun d ↦ read b w i d x)=a i}=
      ∏ i,γ.real (E i) := by
    have hh := hi.meas_iInter hs
    have he : {x | ∀ i,Quantal.winner (fun d ↦ read b w i d x)=a i}=⋂ i,E i := by
      ext x
      simp [E]
    rw [he,measureReal_def,hh,ENNReal.toReal_prod]
    rfl
  have event (ν : Measure (EuclideanSpace ℝ (Index H C))) (F : Set (EuclideanSpace ℝ (Index H C)))
      (hF : MeasurableSet F)
      (hf : ∀ x,modeScale (commonMask c₀) x∈F ↔ x∈F) :
      ν.real F=(ν.map (modeScale (commonMask c₀))).real F := by
    have hh :=
      (hasLaw_map (P:=ν) (modeScale (commonMask c₀)).measurable.aemeasurable).measureReal_eq hF
    have hpre : {x | modeScale (commonMask c₀) x∈F}=F := by
      ext x
      exact hf x
    calc
      ν.real F=ν.real {x | modeScale (commonMask c₀) x∈F} := congrArg ν.real hpre.symm
      _ = _ := hh
  have he := erased_component_law P c₀ m
  have hmarg (i : I) : (multivariateGaussian m S).real (E i)=γ.real (E i) := by
    rw [event _ _ (hE i) (by intro x; simp only [E,Set.mem_ofPred_eq,winner_erased b w c₀ hb]),
      he,← event _ _ (hE i) (by intro x; simp only [E,Set.mem_ofPred_eq,winner_erased b w c₀ hb])]
  have hjoint : (multivariateGaussian m S).real (⋂ i,E i)=γ.real (⋂ i,E i) := by
    rw [event _ _ (MeasurableSet.iInter hE) (by
      intro x; simp only [Set.mem_iInter,E,Set.mem_ofPred_eq,winner_erased b w c₀ hb]),
      he,← event _ _ (MeasurableSet.iInter hE) (by
      intro x; simp only [Set.mem_iInter,E,Set.mem_ofPred_eq,winner_erased b w c₀ hb])]
  have hforall : {x | ∀ i,Quantal.winner (fun d ↦ read b w i d x)=a i}=⋂ i,E i := by
    ext x; simp [E]
  rw [hforall,hjoint,← hforall,hp]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hmarg]
  exact component_choice P U b w c₀ hb i (positive i) (a i)

end ComponentModes
end
end MindFormal.A630EncounterLaws

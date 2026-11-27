import MindFormal.Tools.A630EncounterLaws.ScalarMoments

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix A617Market
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C : Type*} [Fintype C] [Nonempty C] [LinearOrder C]

def eraseCommon (c₀ : C) := modeScale (scalarRetention c₀ 0 1)

omit [Nonempty C] [LinearOrder C] in
theorem erased_covariance (c₀ : C) (α β : ℝ) :
    covarianceTerm (scalarRetention c₀ 0 1) (diagonal (scalarRetention c₀ α β)) 1=
      covarianceTerm (scalarRetention c₀ 0 1) (diagonal (fun _ : C ↦ β)) 1 := by
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i=c₀ <;> simp [covarianceTerm_apply,Matrix.diagonal,scalarRetention,hi]
  · simp [covarianceTerm_apply,Matrix.diagonal,hij]

omit [Nonempty C] [LinearOrder C] in
theorem gaussian_erased_common (c₀ : C) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (m : EuclideanSpace ℝ C) :
    (multivariateGaussian m (diagonal (scalarRetention c₀ α β))).map (eraseCommon c₀)=
      (multivariateGaussian m (diagonal (fun _ : C ↦ β))).map (eraseCommon c₀) := by
  have hS : (diagonal (scalarRetention c₀ α β)).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i ↦ by unfold scalarRetention; split_ifs <;> assumption)
  have hT : (diagonal (fun _ : C ↦ β)).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun _ ↦ hβ)
  apply Measure.ext_of_charFun
  funext t
  unfold eraseCommon
  rw [charFun_modeScale,charFun_modeScale,charFun_multivariateGaussian hS,
    charFun_multivariateGaussian hT,quadratic_modeScale,quadratic_modeScale,erased_covariance]

theorem winner_erased_common (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C))
    (c₀ : C) (hb : b c₀=uniformVector) (x : EuclideanSpace ℝ C) :
    Quantal.winner (b.repr.symm (eraseCommon c₀ x)).ofLp=Quantal.winner (b.repr.symm x).ofLp := by
  have hh := scalar_retention_physical b c₀ hb 0 1 (b.repr.symm x)
  simp only [LinearIsometryEquiv.apply_symm_apply,zero_smul,one_smul,zero_add] at hh
  change Quantal.winner (b.repr.symm (modeScale (scalarRetention c₀ 0 1) x)).ofLp=_
  rw [hh]
  change Quantal.winner (fun a ↦ b.repr.symm x a-average (b.repr.symm x).ofLp)=_
  exact Quantal.winner_offset _ _

theorem physical_winner_set (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C)) (a : C) :
    MeasurableSet {x | Quantal.winner (b.repr.symm x).ofLp=a} := by
  let : MeasurableSpace C := ⊤
  have hm : Measurable (fun x : EuclideanSpace ℝ C ↦ (b.repr.symm x).ofLp) := by
    fun_prop
  have hw : Measurable (fun x : EuclideanSpace ℝ C ↦ Quantal.winner (b.repr.symm x).ofLp) := by
    have hh := (Quantal.winner_measurable (0:C→ℝ)).comp hm
    change Measurable (fun x : EuclideanSpace ℝ C ↦
      Quantal.winner (fun a ↦ (0:C→ℝ) a+(b.repr.symm x).ofLp a)) at hh
    simpa only [Pi.zero_apply,zero_add] using hh
  exact hw (measurableSet_singleton a)

theorem scalar_stationary_choice (P : ScalarReference) (U : C → ℝ)
    (b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C)) (c₀ : C) (hb : b c₀=uniformVector)
    (a : C) :
    (multivariateGaussian (b.repr (P.target U)) (retainedCov (P.rho c₀) P.Q)).real
      {x | Quantal.winner (b.repr.symm x).ofLp=a}=
      ∫ z : ℝ,gaussianPDFReal 0 1 z*
        ∏ d : {d : C // d≠a},normalCDF (z+
          P.gain*(U a-U d)/(P.blank/Real.sqrt (1-P.rhoMinus (C:=C)^2))) := by
  let β := P.blank^2/(1-P.rhoMinus (C:=C)^2)
  let α := P.blank^2/(1-P.rhoPlus (C:=C)^2)
  have hm : 0<1-P.rhoMinus (C:=C)^2 := by
    have hh := retention_square (P.retentions (C:=C)).2.1.le (P.retentions (C:=C)).2.2
    linarith [hh.2]
  have hp : 0<1-P.rhoPlus (C:=C)^2 := by
    have hh := retention_square (P.retentions (C:=C)).1.1.le (P.retentions (C:=C)).1.2
    linarith [hh.2]
  have hβ : 0<β := div_pos (sq_pos_of_pos P.blank_positive) hm
  have hα : 0<α := div_pos (sq_pos_of_pos P.blank_positive) hp
  let σ : ℝ≥0 := ⟨P.blank/Real.sqrt (1-P.rhoMinus (C:=C)^2),
    (div_pos P.blank_positive (Real.sqrt_pos.mpr hm)).le⟩
  have hs : 0<σ := div_pos P.blank_positive (Real.sqrt_pos.mpr hm)
  have hσ : (σ:ℝ)^2=β := by
    change (P.blank/Real.sqrt (1-P.rhoMinus (C:=C)^2))^2=_
    rw [div_pow,Real.sq_sqrt hm.le]
  let δ := multivariateGaussian (b.repr (P.target U)) (diagonal (fun _ : C ↦ β))
  have hδ : (diagonal (fun _ : C ↦ β)).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun _ ↦ hβ.le)
  have he := gaussian_erased_common c₀ hα.le hβ.le (b.repr (P.target U))
  have hset := physical_winner_set b a
  have hevent (ν : Measure (EuclideanSpace ℝ C)) :
      ν.real {x | Quantal.winner (b.repr.symm x).ofLp=a}=
        (ν.map (eraseCommon c₀)).real {x | Quantal.winner (b.repr.symm x).ofLp=a} := by
    have hh := (hasLaw_map (P:=ν) (eraseCommon c₀).measurable.aemeasurable).measureReal_eq hset
    simpa only [Set.preimage_ofPred_eq,winner_erased_common b c₀ hb] using hh
  rw [show retainedCov (P.rho c₀) P.Q=diagonal (scalarRetention c₀ α β) from
    scalar_retainedCov _ _ _ _]
  rw [hevent,he,← hevent]
  have hc := independent_read_choice (fun a i ↦ b i a) (b.repr (P.target U)) hδ hs
    (by
      intro a d
      rw [readCov_diagonal]
      rw [← Finset.sum_mul,basis_frame,← hσ]
      split_ifs <;> ring) a
  have hemean (d : C) : (∑ i,b i d*b.repr (P.target U) i)=P.target U d := by
    rw [← modeRead_apply,basis_read,LinearIsometryEquiv.symm_apply_apply]
  simp_rw [hemean] at hc
  have hresp : Quantal.response (δ.map
      (fun x c ↦ modeRead (fun i ↦ b i c) x-P.target U c)) (P.target U).ofLp a=
      δ.real {x | Quantal.winner (b.repr.symm x).ofLp=a} := by
    unfold Quantal.response
    let : MeasurableSpace C := ⊤
    have hw : MeasurableSet {e : C→ℝ | Quantal.winner (fun d ↦ P.target U d+e d)=a} :=
      Quantal.winner_measurable (P.target U).ofLp (measurableSet_singleton a)
    rw [← (hasLaw_map (P:=δ) (by fun_prop : AEMeasurable
      (fun x c ↦ modeRead (fun i ↦ b i c) x-P.target U c) δ)).measureReal_eq hw]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,add_sub_cancel,basis_read]
  rw [← hresp]
  rw [hc]
  congr 1
  ext z
  congr 1
  apply Finset.prod_congr rfl
  intro d _
  rw [P.target_contrast]
  rfl

end
end MindFormal.A630EncounterLaws

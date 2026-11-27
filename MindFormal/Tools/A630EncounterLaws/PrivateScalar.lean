import MindFormal.Tools.A630EncounterLaws.ScalarChoice

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix A617Market
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

def privateStationary {C : Type*} [Fintype C] (ρ : C → ℝ) (m : EuclideanSpace ℝ C)
    (z : ℕ → EuclideanSpace ℝ C) := m+∑' k,modeScale (fun i ↦ ρ i^k) (z k)

theorem privateStationary_measurable {C : Type*} [Fintype C]
    (ρ : C → ℝ) (m : EuclideanSpace ℝ C) : Measurable (privateStationary ρ m) := by
  apply measurable_const.add
  apply Measurable.tsum
  intro k
  exact (modeScale (fun i ↦ ρ i^k)).measurable.comp (measurable_pi_apply k)

theorem private_scalar_distribution {I Ω : Type*} [Fintype I]
    {C : I → Type*} [∀ i,Fintype (C i)] [∀ i,Nonempty (C i)] [∀ i,LinearOrder (C i)]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : I → ScalarReference) (U : ∀ i,C i → ℝ) (c₀ : ∀ i,C i)
    (b : ∀ i,OrthonormalBasis (C i) ℝ (EuclideanSpace ℝ (C i)))
    (hb : ∀ i,b i (c₀ i)=uniformVector)
    (Z : ∀ i,ℕ → Ω → EuclideanSpace ℝ (C i))
    (hZ : ∀ i k,HasLaw (Z i k) (multivariateGaussian 0 (P i).Q) μ)
    (times : ∀ i,iIndepFun (Z i) μ)
    (privateStreams : iIndepFun (fun i ω ↦ fun k ↦ Z i k ω) μ) (a : ∀ i,C i) :
    let Y := fun i ω ↦ privateStationary ((P i).rho (c₀ i))
      ((b i).repr ((P i).target (U i))) (fun k ↦ Z i k ω)
    (∀ i,HasLaw (Y i)
      (multivariateGaussian ((b i).repr ((P i).target (U i)))
        (retainedCov ((P i).rho (c₀ i)) (P i).Q)) μ) ∧
    μ.map (fun ω i ↦ Y i ω)=Measure.pi (fun i ↦
      multivariateGaussian ((b i).repr ((P i).target (U i)))
        (retainedCov ((P i).rho (c₀ i)) (P i).Q)) ∧
    μ.real {ω | ∀ i,Quantal.winner ((b i).repr.symm (Y i ω)).ofLp=a i}=
      ∏ i,∫ z : ℝ,gaussianPDFReal 0 1 z*
        ∏ d : {d : C i // d≠a i},normalCDF (z+
          (P i).gain*(U i (a i)-U i d)/
            ((P i).blank/Real.sqrt (1-(P i).rhoMinus (C:=C i)^2))) := by
  dsimp only
  let m := fun i ↦ (b i).repr ((P i).target (U i))
  let γ := fun i ↦ multivariateGaussian (m i) (retainedCov ((P i).rho (c₀ i)) (P i).Q)
  let Y := fun i ω ↦ privateStationary ((P i).rho (c₀ i)) (m i) (fun k ↦ Z i k ω)
  have hY (i : I) : HasLaw (Y i) (γ i) μ := by
    have hs := gaussian_series_law ((P i).rho_nonnegative (c₀ i))
      ((P i).rho_lt_one (c₀ i)) (P i).Q_positive (Z i) (hZ i) (times i)
    have hh := (hasLaw_map (measurable_const_add (m i)).aemeasurable).fun_comp hs
    rw [gaussian_translate _ (retainedCov_positive ((P i).rho_nonnegative (c₀ i))
      ((P i).rho_lt_one (c₀ i)) (P i).Q_positive)] at hh
    exact hh
  have independent : iIndepFun Y μ := privateStreams.comp
    (fun i ↦ privateStationary ((P i).rho (c₀ i)) (m i))
    (fun _ ↦ privateStationary_measurable _ _)
  have hmap : μ.map (fun ω i ↦ Y i ω)=Measure.pi γ := by
    rw [independent.map_fun_eq_pi_map (fun i ↦ (hY i).aemeasurable)]
    simp_rw [(hY _).map_eq]
  refine ⟨hY,hmap,?_⟩
  let S := fun i ↦ {x | Quantal.winner ((b i).repr.symm x).ofLp=a i}
  have hs : MeasurableSet (Set.pi univ S) :=
    MeasurableSet.pi (to_countable _) (fun i _ ↦ physical_winner_set (b i) (a i))
  have hl : HasLaw (fun ω i ↦ Y i ω) (Measure.pi γ) μ :=
    ⟨AEMeasurable.of_eval (fun i ↦ (hY i).aemeasurable),hmap⟩
  have he : {ω | ∀ i,Quantal.winner ((b i).repr.symm (Y i ω)).ofLp=a i}=
      (fun ω i ↦ Y i ω) ⁻¹' Set.pi univ S := by ext ω; simp [S]
  rw [he]
  change μ.real {ω | (fun ω i ↦ Y i ω) ω ∈ Set.pi univ S} = _
  calc
    _ = (Measure.pi γ).real (Set.pi univ S) := hl.measureReal_eq hs
    _ = _ := ?_
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact scalar_stationary_choice (P i) (U i) (b i) (c₀ i) (hb i) (a i)

end
end MindFormal.A630EncounterLaws

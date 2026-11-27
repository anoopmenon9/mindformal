import MindFormal.Tools.GroupsWorld.LocalizedIto
import MindFormal.Tools.GroupsWorld.StochasticMean

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq

variable {I : Type*} [Fintype I]

def coordinateSquare (c : I) (x : I → ℝ) : ℝ := x c^2

theorem coordinateSquare_smooth (c : I) : ContDiff ℝ 2 (coordinateSquare c) :=
  (contDiff_apply ℝ ℝ c).pow 2

omit [Fintype I] in
theorem coordinateSquare_fderiv [Finite I] (c : I) (x : I → ℝ) :
    fderiv ℝ (coordinateSquare c) x=(2*x c) • ContinuousLinearMap.proj c := by
  let : Fintype I := Fintype.ofFinite I
  change fderiv ℝ (fun y : I → ℝ ↦ y c^2) x=_
  simpa only [two_smul,← two_mul,show 2-1=1 from rfl,pow_one]
    using ((hasFDerivAt_apply (𝕜:=ℝ) c x).pow 2).fderiv

theorem coordinateSquare_second (c : I) (x : I → ℝ) :
    secondFDeriv (coordinateSquare c) x=
      ((2:ℝ) • (ContinuousLinearMap.proj c : (I → ℝ) →L[ℝ] ℝ)).smulRight
        (ContinuousLinearMap.proj c : (I → ℝ) →L[ℝ] ℝ) := by
  change fderiv ℝ (fun y ↦ fderiv ℝ (coordinateSquare c) y) x=_
  simp_rw [coordinateSquare_fderiv]
  exact (((hasFDerivAt_apply c x).const_mul 2).smul_const
    (ContinuousLinearMap.proj c : (I → ℝ) →L[ℝ] ℝ)).fderiv

omit [Fintype I] in
theorem coordinateSquare_first [Finite I] (c : I) (x : I → ℝ) (i : I) :
    stateFirst (coordinateSquare c) x i=if i=c then 2*x c else 0 := by
  let : Fintype I := Fintype.ofFinite I
  rw [stateFirst,coordinateSquare_fderiv]
  by_cases hi : i=c
  · subst i
    simp [stateBasis]
  · simp [stateBasis,hi,Ne.symm hi]

theorem coordinateSquare_hessian (c : I) (x : I → ℝ) (i j : I) :
    stateSecond (coordinateSquare c) x i j=if i=c ∧ j=c then 2 else 0 := by
  rw [stateSecond,coordinateSquare_second]
  by_cases hi : i=c <;> by_cases hj : j=c <;>
    simp [stateBasis,hi,hj]

theorem square_stieltjes (c : I) (X A : ℝ≥0 → I → ℝ) (T : ℝ≥0) :
    finiteStieltjes (coordinateSquare c) X A T=
      StieltjesParts.localIntegral T (fun t ↦ A t c) (fun t ↦ 2*X t c) := by
  simp only [finiteStieltjes,coordinateSquare_first]
  rw [Finset.sum_eq_single c]
  · simp
  · intro i _ hic
    simp only [hic,ite_false]
    simp [StieltjesParts.localIntegral,StieltjesParts.integral]
  · simp

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}

omit [IsProbabilityMeasure μ] [Countable J] in
theorem square_covariance (c : I) (T : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) (X : ℝ≥0 → Ω → I → ℝ) (ω : Ω) :
    (1/2:ℝ)*finiteCovarianceTerm (coordinateSquare c) T f X ω=
      ∫ t in Ioc 0 T,rowCovDensity (f c) (f c) (t,ω) ∂timeMeasure := by
  simp only [finiteCovarianceTerm,coordinateSquare_hessian]
  have he i j : (∫ t in Ioc 0 T,(if i=c ∧ j=c then (2:ℝ) else 0)*
      rowCovDensity (f i) (f j) (t,ω) ∂timeMeasure)=
      if i=c ∧ j=c then 2*(∫ t in Ioc 0 T,rowCovDensity (f c) (f c) (t,ω) ∂timeMeasure)
        else 0 := by
    by_cases h : i=c ∧ j=c
    · rcases h with ⟨rfl,rfl⟩
      simp only [and_self,ite_true,integral_const_mul]
    · simp only [h,ite_false,zero_mul,integral_zero]
  simp_rw [he]
  rw [Finset.sum_eq_single c]
  · simp
  · intro i _ hi
    simp only [hi,false_and,ite_false,Finset.sum_const_zero]
  · simp

end
end MindFormal.A617Market

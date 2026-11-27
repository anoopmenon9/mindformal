import MindFormal.Tools.GroupsWorld.LocalizedIto
import MindFormal.Tools.GroupsWorld.RowCovarianceAlgebra
set_option linter.style.header false

/-! BF1.3's finite feature energy. The coordinates below are differences of
actual activities; the row supplied to Itô is the difference of the two
original rows on their declared common filtration. -/
namespace MindFormal.A605Feature
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld
open scoped NNReal BigOperators Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

def energy (x : I → ℝ) : ℝ := ∑ i, (x i)^2

omit [DecidableEq I] in
theorem energy_smooth : ContDiff ℝ 2 (energy (I := I)) := by
  unfold energy
  fun_prop

omit [DecidableEq I] in
theorem energy_fderiv (x : I → ℝ) :
    fderiv ℝ energy x = ∑ i, (2*x i) • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ) := by
  have h : HasFDerivAt (energy (I := I))
      (∑ i, (2*x i) • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)) x := by
    apply HasFDerivAt.fun_sum
    intro i _
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2
  exact h.fderiv

theorem energy_first (x : I → ℝ) (i : I) : stateFirst energy x i = 2*x i := by
  rw [stateFirst, energy_fderiv]
  simp [stateBasis, Pi.single_apply, mul_ite]

theorem energy_second (x : I → ℝ) (i j : I) :
    stateSecond energy x i j = if i=j then 2 else 0 := by
  have he : (fun y : I → ℝ ↦ fderiv ℝ energy y) =
      fun y ↦ ∑ k, (2*y k) • (ContinuousLinearMap.proj k : (I → ℝ) →L[ℝ] ℝ) :=
    funext energy_fderiv
  unfold stateSecond secondFDeriv
  change ((fderiv ℝ (fun y : I → ℝ ↦ fderiv ℝ energy y) x)
    (stateBasis i)) (stateBasis j) = _
  rw [he]
  have hh := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun k (y : I → ℝ) ↦ (2*y k) •
      (ContinuousLinearMap.proj k : (I → ℝ) →L[ℝ] ℝ))
    (fun k _ ↦ (((hasFDerivAt_apply (𝕜 := ℝ) k x).const_mul 2).smul_const
      (ContinuousLinearMap.proj k : (I → ℝ) →L[ℝ] ℝ)))
  rw [hh.fderiv]
  simp [stateBasis, Pi.single_apply, mul_ite, eq_comm]

/-- The normal-push integrand at a simultaneous zero-floor contact is
nonpositive. The two regulator increments are nonnegative and each is
supported at its own zero activity; neither needs a time density. -/
theorem floor_pair_sign {x y k l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hsx : k ≠ 0 → x = 0) (hsy : l ≠ 0 → y = 0) :
    2*(x-y)*(k-l) ≤ 0 := by
  have hxk : x*k=0 := by
    by_cases h : k=0
    · simp [h]
    · simp [hsx h]
  have hyl : y*l=0 := by
    by_cases h : l=0
    · simp [h]
    · simp [hsy h]
  nlinarith [mul_nonneg hy hk, mul_nonneg hx hl]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] [Countable J] in
/-- The quadratic term is the energy of the actual difference row. In
particular a shared source contributes its cross covariance; no independent
probe replacement is made. -/
theorem energy_covariance (T : ℝ≥0) (f : I → OriginalRow ℱ μ T J)
    (X : ℝ≥0 → Ω → I → ℝ) (ω : Ω) :
    (1/2 : ℝ)*finiteCovarianceTerm energy T f X ω =
      ∑ i, rowCovPath (f i) (f i) T ω := by
  rw [finiteCovarianceTerm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [energy_second, ite_true, integral_const_mul, rowCovPath,
      driftPath, min_self]
    ring
  · intro j _ hji
    simp [energy_second, Ne.symm hji]
  · simp

/-- Explicit finite-feature Stieltjes term: it retains twice the moving
difference against the entire finite-variation path, including its normal
push. -/
theorem energy_stieltjes (X A : ℝ≥0 → I → ℝ) (T : ℝ≥0) :
    finiteStieltjes energy X A T =
      ∑ i, StieltjesParts.localIntegral T (fun s ↦ A s i) (fun s ↦ 2*X s i) := by
  simp only [finiteStieltjes, energy_first]

end
end MindFormal.A605Feature

import MindFormal.Example.ReadWitnessComparison
set_option linter.style.header false

namespace MindFormal.ReadWitness
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- Rational evaluation of the original target; it is not a new dynamics. -/
def targetQ (σ g : ℚ) (load : Fin 4 → ℚ) (i : Fin 4) : ℚ :=
  max (load i / (σ + ∑ j, load j) - g) 0

/-- Rational evaluation of the complete-pool support error formula. -/
def errorQ (σ : ℚ) (load err : Fin 4 → ℚ) (i : Fin 4) : ℚ :=
  (err i + load i / (σ + ∑ j, load j) * ∑ j, err j) /
    (σ + ∑ j, max (load j - err j) 0)

/-- The rational target is exactly the original complete-pool real target, for arbitrary
primitive rational data. -/
theorem target_cast (σ g : ℚ) (load : Fin 4 → ℚ) (i : Fin 4) :
    (targetQ σ g load i : ℝ) = normalizedTarget σ g (fun j ↦ (load j : ℝ)) i := by
  simp [targetQ,normalizedTarget,pool]

/-- The rational support-error expression is exactly the original complete-pool comparison
bill. -/
theorem error_cast (σ : ℚ) (load err : Fin 4 → ℚ) (i : Fin 4) :
    (errorQ σ load err i : ℝ) =
      comparisonTargetError σ (fun j ↦ (load j : ℝ)) (fun j ↦ (err j : ℝ)) i := by
  simp [errorQ,comparisonTargetError,comparisonPool,pool]

variable {σ g α : ℚ} {W : Fin 4 → Fin 4 → ℚ} {v : Fin 4 → Fin 2 → ℚ} {race : Bool}
variable (hD : (data σ g α W v race).Admissible)
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
variable (u : Fin 4 → ℚ) (hu : ∀ i, 0 ≤ u i)
variable (hg : (1 / 100000000 : ℚ) ≤ g) (hc : DriftChecked σ g α W v race u)

/-- All 28 noisy rows share one explicit failure bound. Trace rows have
zero loading; the estimate also tolerates counting all 32 coordinates. -/
theorem failure_le : (box hD G hG u hu hg hc).errorProbability ≤ 1 / 1000000 := by
  have he : (100000000 : ℝ) ≤ Real.exp 50000000000 := by
    linarith [Real.add_one_le_exp (50000000000 : ℝ)]
  have hh : Real.exp (-50000000000) ≤ 1 / 100000000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  apply (min_le_right _ _).trans
  norm_num [box,CoordinateIndex,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  linarith

end
end MindFormal.ReadWitness

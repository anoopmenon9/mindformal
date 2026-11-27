import MindFormal.Example.ReadWitnessClocks
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReadWitness
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {σ g α : ℚ} {W : Fin 4 → Fin 4 → ℚ} {v : Fin 4 → Fin 2 → ℚ} {race : Bool}
variable (hD : (data σ g α W v race).Admissible)
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
variable (u : Fin 4 → ℚ) (hu : ∀ i, 0 ≤ u i)
variable (hg : (1 / 100000000 : ℚ) ≤ g) (hc : DriftChecked σ g α W v race u)
variable (load err : Fin 4 → ℚ) (hl : ∀ i, 0 ≤ load i)
variable (checked : SupportChecked σ g α W v race u 0 1 load err)

/-- Nonnegativity of the computed reference is derived, not an extra hold. -/
theorem reference_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) (i : Fin 4) :
    0 ≤ (comparison hD G hG u hu hg hc load err hl checked).reference i t := by
  rw [reference_eq hD G hG u hu hg hc load err hl checked ht]
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1])))
    (le_max_right _ _)

/-- The original output certificate with the entire two-element value bank.
Zero weight is a property of this declared read, not a frozen value element. -/
def output : OutputComparison (comparison hD G hG u hu hg hc load err hl checked) where
  value := fun i b _ ↦ v i b
  initialError := fun _ _ _ ↦ 0
  initial := by rintro s0 rfl i b a; norm_num [start,data,mindValue]
  activityModulus := fun _ ↦ if race then 1 else 0
  valueModulus := fun _ b _ ↦ if race && b == 0 then 1 else 0
  activity_nonneg := by intro i; split <;> norm_num
  value_nonneg := by intro i b a; split <;> norm_num
  read_bound := by
    rintro s0 rfl s hs t ht i
    have hx := reference_nonneg hD G hG u hu hg hc load err hl checked ht i
    cases race
    · norm_num [experiment,mind,RationalMind.toInstance,data,RationalMind.readMap,
        physicalReadState,physicalReadReal,linearRead_apply,Fin.sum_univ_succ]
    · norm_num [experiment,mind,RationalMind.toInstance,data,RationalMind.readMap,
        physicalReadState,physicalReadReal,linearRead_apply,Fin.sum_univ_succ,
        max_eq_left hx]
      convert abs_add_le (mindActivity s.val i -
        (comparison hD G hG u hu hg hc load err hl checked).reference i t)
        (mindValue s.val i 0 () - (v i 0 : ℝ)) using 1
      congr 1
      ring

/-- The computed score uses the declared prepared value; every actual value
excursion remains charged by `OutputComparison.error` and `refinedError`. -/
theorem score_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) (i : Fin 4) :
    (output hD G hG u hu hg hc load err hl checked).score t i =
      if race then (comparison hD G hG u hu hg hc load err hl checked).reference i t +
        (v i 0 : ℝ) else 0 := by
  have hx := reference_nonneg hD G hG u hu hg hc load err hl checked ht i
  cases race <;>
    norm_num [OutputComparison.score,output,experiment,mind,RationalMind.toInstance,data,
      RationalMind.readMap,physicalReadReal,linearRead_apply,Fin.sum_univ_succ,max_eq_left hx]

/-- The score bill contains the full activity allowance and the one nonzero
value-read weight, with no value-rate identification or value hold. -/
theorem output_error (t : ℝ) (i : Fin 4) :
    (output hD G hG u hu hg hc load err hl checked).error t i =
      if race then (comparison hD G hG u hu hg hc load err hl checked).activityError i t +
        1 / 1000000 else 0 := by
  cases race <;> norm_num [OutputComparison.error,output,box,Fin.sum_univ_succ]

end
end MindFormal.ReadWitness

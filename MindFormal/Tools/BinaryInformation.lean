import Mathlib
set_option linter.style.header false

/-! 25.1, PG1.17: the attained optimum over all measurable binary reads. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory

variable {Y : Type*} [MeasurableSpace Y]

/-- Total variation in the entry's convention: no factor two. -/
def totalVariation (μ ν : Measure Y) : ℝ :=
  sSup {r | ∃ A : Set Y, MeasurableSet A ∧ r = |μ.real A - ν.real A|}

/-- The measurable decision that returns one where its density is larger. -/
def densityDecision (μ ν : Measure Y) : Set Y :=
  {y | μ.rnDeriv (μ + ν) y < ν.rnDeriv (μ + ν) y}

theorem densityDecision_measurable (μ ν : Measure Y) :
    MeasurableSet (densityDecision μ ν) :=
  measurableSet_lt (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)

private theorem measureReal_le_of_density (μ ν ρ : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ]
    (hμ : μ ≪ ρ) (hν : ν ≪ ρ) {A : Set Y} (hA : MeasurableSet A)
    (h : ∀ y ∈ A, μ.rnDeriv ρ y ≤ ν.rnDeriv ρ y) : μ.real A ≤ ν.real A := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  calc
    μ A = (ρ.withDensity (μ.rnDeriv ρ)) A :=
      congrArg (fun m : Measure Y ↦ m A) (Measure.withDensity_rnDeriv_eq μ ρ hμ).symm
    _ ≤ (ρ.withDensity (ν.rnDeriv ρ)) A := by
      rw [withDensity_apply _ hA, withDensity_apply _ hA]
      exact setLIntegral_mono' hA h
    _ = ν A := congrArg (fun m : Measure Y ↦ m A) (Measure.withDensity_rnDeriv_eq ν ρ hν)

/-- The density decision maximizes the signed probability difference. -/
theorem densityDecision_max (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set Y} (hS : MeasurableSet S) :
    ν.real S - μ.real S ≤ ν.real (densityDecision μ ν) - μ.real (densityDecision μ ν) := by
  let A := densityDecision μ ν
  have hA : MeasurableSet A := densityDecision_measurable μ ν
  have hμ : μ ≪ μ + ν := (show μ ≤ μ from le_rfl).absolutelyContinuous.add_right ν
  have hν : ν ≪ μ + ν := (show ν ≤ ν from le_rfl).absolutelyContinuous.add_right' μ
  have hpos : μ.real (A \ S) ≤ ν.real (A \ S) :=
    measureReal_le_of_density μ ν (μ + ν) hμ hν (hA.diff hS) fun y hy ↦ hy.1.le
  have hneg : ν.real (S \ A) ≤ μ.real (S \ A) :=
    measureReal_le_of_density ν μ (μ + ν) hν hμ (hS.diff hA) fun y hy ↦ le_of_not_gt hy.2
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := S) hA
  have h₂ := measureReal_inter_add_sdiff (μ := ν) (s := S) hA
  have h₃ := measureReal_inter_add_sdiff (μ := μ) (s := A) hS
  have h₄ := measureReal_inter_add_sdiff (μ := ν) (s := A) hS
  rw [inter_comm A S] at h₃ h₄
  linarith

/-- PG1.17: the supremum of absolute event differences is attained by this set. -/
theorem totalVariation_attained (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    totalVariation μ ν = ν.real (densityDecision μ ν) - μ.real (densityDecision μ ν) ∧
      ∀ S : Set Y, MeasurableSet S → |μ.real S - ν.real S| ≤ totalVariation μ ν := by
  let A := densityDecision μ ν
  let d := ν.real A - μ.real A
  have hnon : 0 ≤ d := by
    have hh := densityDecision_max μ ν MeasurableSet.empty
    simpa only [measureReal_empty, sub_self] using hh
  have hbound : ∀ S : Set Y, MeasurableSet S → |μ.real S - ν.real S| ≤ d := by
    intro S hS
    have h₁ := densityDecision_max μ ν hS
    have h₂ := densityDecision_max μ ν hS.compl
    have hμ := probReal_add_probReal_compl (μ := μ) hS
    have hν := probReal_add_probReal_compl (μ := ν) hS
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmem : d ∈ {r | ∃ S : Set Y, MeasurableSet S ∧ r = |μ.real S - ν.real S|} := by
    refine ⟨A, densityDecision_measurable μ ν, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg hnon]
  have heq : totalVariation μ ν = d := by
    apply le_antisymm
    · exact csSup_le ⟨d, hmem⟩ (by rintro r ⟨S, hS, rfl⟩; exact hbound S hS)
    · exact le_csSup ⟨d, by rintro r ⟨S, hS, rfl⟩; exact hbound S hS⟩ hmem
  exact ⟨heq, fun S hS ↦ heq.symm ▸ hbound S hS⟩

/-- Equal-prior binary error; the decision event returns one. -/
def binaryRisk (μ ν : Measure Y) (A : Set Y) : ℝ := (μ.real A + ν.real Aᶜ) / 2

/-- The least risk is attained, not merely a lower bound. -/
theorem binary_optimum (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    binaryRisk μ ν (densityDecision μ ν) = (1 - totalVariation μ ν) / 2 ∧
      ∀ A : Set Y, MeasurableSet A →
        (1 - totalVariation μ ν) / 2 ≤ binaryRisk μ ν A := by
  obtain ⟨heq, hbound⟩ := totalVariation_attained μ ν
  constructor
  · have hh := probReal_add_probReal_compl (μ := ν) (densityDecision_measurable μ ν)
    dsimp only [binaryRisk]; linarith
  · intro A hA
    have hh := probReal_add_probReal_compl (μ := ν) hA
    have hb := (abs_le.mp (hbound A hA)).1
    dsimp only [binaryRisk]; linarith

/-- PG1.17's exact necessary and sufficient information condition. -/
theorem optimum_le_iff (μ ν : Measure Y) (ε : ℝ) :
    (1 - totalVariation μ ν) / 2 ≤ ε ↔ 1 - 2 * ε ≤ totalVariation μ ν := by
  constructor <;> intro h <;> linarith

/-- Attainment turns the optimum's threshold into an actual measurable decision. -/
theorem binary_error_possible (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ) :
    (∃ A : Set Y, MeasurableSet A ∧ binaryRisk μ ν A ≤ ε) ↔
      1 - 2 * ε ≤ totalVariation μ ν := by
  obtain ⟨heq, hmin⟩ := binary_optimum μ ν
  constructor
  · rintro ⟨A, hA, hε⟩; linarith [hmin A hA]
  · intro h
    refine ⟨densityDecision μ ν, densityDecision_measurable μ ν, ?_⟩
    rw [heq]; linarith

/-- Every measurable decision pays at least one minus TV in its two errors. -/
theorem binary_errors_lower (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set Y} (hA : MeasurableSet A) :
    1 - totalVariation μ ν ≤ μ.real A + ν.real Aᶜ := by
  have hh := (binary_optimum μ ν).2 A hA
  dsimp only [binaryRisk] at hh
  linarith

/-- A certified store error strictly below the internal optimum beats every
measurable decision on that same available-read experiment. -/
theorem store_strictly_better (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {εstore : ℝ}
    (h : εstore < (1 - totalVariation μ ν) / 2) {A : Set Y} (hA : MeasurableSet A) :
    εstore < binaryRisk μ ν A := h.trans_le ((binary_optimum μ ν).2 A hA)

end
end MindFormal.Page

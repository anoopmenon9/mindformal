import MindFormal.Run.OwnRun
import MindFormal.Tools.MatrixExcursion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

def ownFailure (σ : ℝ) (H : ℝ≥0) (a : Unit → ℝ) : ℝ :=
  ∑ _ : CoordinateIndex (Fin 6) 1 Unit Unit,
    2*Real.exp (-(σ*a ())^2/(2*(σ^2*H)))

/-- A global row bound prices the complete own driver, after all
truncations have been removed. It changes only the allowance interface. -/
def boundedOwnDriver (E : StateExperiment Ω 6 1 Unit Unit Unit)
    {σ : ℝ} (hσ : 0<σ)
    (hrow : ∀ c z,z∈instanceArgumentDomain →
      ∑ k,(E.mind.amplitude z c k)^2 ≤ σ^2) :
    NoiseDriver E.ground.μ E.ground.filtration
      (CoordinateIndex (Fin 6) 1 Unit Unit) Unit :=
  { E.ownDriver with
    allow := fun a _ ↦ σ*a ()
    failure := ownFailure σ
    stray := by
      intro _ H a ha
      have hsub : {ω | ¬∀ t,t ≤ H → ∀ c,|E.ownPath t ω c| ≤ σ*a ()} ⊆
          ⋃ c,{ω | ∃ t ≤ H,σ*a () ≤ |E.ownPath t ω c|} := by
        intro ω hω
        simp only [mem_ofPred_eq,not_forall,not_le] at hω
        obtain ⟨t,ht,c,hc⟩ := hω
        exact mem_iUnion.mpr ⟨c,t,ht,hc.le⟩
      exact (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun c _ ↦ E.own_tail c hσ (hrow c) H (mul_pos hσ (ha ())))) }

def boundedOwnExperiment (E : StateExperiment Ω 6 1 Unit Unit Unit)
    {σ : ℝ} (hσ : 0<σ)
    (hrow : ∀ c z,z∈instanceArgumentDomain →
      ∑ k,(E.mind.amplitude z c k)^2 ≤ σ^2) :
    NoiseExperiment Ω 6 1 Unit Unit Unit
      (driverCase Ω (CoordinateIndex (Fin 6) 1 Unit Unit) Unit) :=
  { E.own with noise := boundedOwnDriver E hσ hrow }

/-- The physical object used for native records is exactly the one
whose driver has the new quantitative allowance. -/
theorem bounded_own_global (E : StateExperiment Ω 6 1 Unit Unit Unit)
    {σ : ℝ} (hσ : 0<σ)
    (hrow : ∀ c z,z∈instanceArgumentDomain →
      ∑ k,(E.mind.amplitude z c k)^2 ≤ σ^2) (ω : Ω) :
    (boundedOwnExperiment E hσ hrow).data.toPhysicalNoiseData.globalData ω=
      E.own.data.toPhysicalNoiseData.globalData ω := rfl

/-- Level 1000 gives a uniform price below one thousandth on every
positive horizon at most two, independently of the positive loading. -/
theorem own_failure_small {σ : ℝ} (hσ : 0<σ) {H : ℝ≥0}
    (hH : (H : ℝ)∈Ioc (0 : ℝ) 2) :
    ownFailure σ H (fun _ ↦ 1000) ≤ (1/1000 : ℝ) := by
  have hq : (250000 : ℝ) ≤ (σ*1000)^2/(2*(σ^2*H)) := by
    apply (le_div_iff₀ (by positivity [hH.1])).mpr
    nlinarith [mul_le_mul_of_nonneg_left hH.2 (sq_nonneg σ)]
  have he : Real.exp (-(σ*1000)^2/(2*(σ^2*H))) ≤
      Real.exp (-(250000 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_le_neg hq
  have hp : Real.exp (-(250000 : ℝ)) ≤ 1/250001 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.add_one_le_exp (250000 : ℝ)])
  have hall : ownFailure σ H (fun _ ↦ 1000) ≤ (108 : ℝ)/250001 := by
    unfold ownFailure
    calc
      _ ≤ ∑ _ : CoordinateIndex (Fin 6) 1 Unit Unit,(2 : ℝ)/250001 :=
        Finset.sum_le_sum (fun _ _ ↦ by linarith)
      _ = _ := by norm_num [CoordinateIndex]
  linarith

end
end MindFormal.A695LogicPaper.TC7

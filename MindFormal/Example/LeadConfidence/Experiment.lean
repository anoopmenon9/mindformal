import MindFormal.Example.LeadConfidence.World
import MindFormal.Run.RestartedExcursion
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The entire moving family is an original StateExperiment. The solver's
truncation bound is derived from the primitive loading, not an enclosure of
the eventual state. The two answers retain their interior entering state. -/
def experiment {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ) (d : ℝ) (hd : |d|<3/5) :
    StateExperiment Ω 6 2 Unit Unit LC where
  mind := nonlinearMind (table υ ρ) (table_admissible hυ hρ) ρ ρ 1
  admission := nonlinear_admission _ _ (by exact_mod_cast hρ) (by exact_mod_cast hρ) (by norm_num)
  ground := G
  completed := hG
  world := world G hυ hρ d hd
  start := ⟨fun _ ↦ TaskPreparations.start (table υ ρ)
    (fun i ↦ by dsimp [table,TaskPreparations.data]; split_ifs <;> norm_num)
    (fun _ ↦ by simp [table,TaskPreparations.data]),measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun c ↦ 1+∑ j,(loading υ ρ c j : ℝ)^2
  bound_pos := fun c ↦ by positivity
  amp_bound := by
    intro c z _ _ _
    change (∑ j,(1*(loading υ ρ c j : ℝ))^2) ≤ _
    simp only [one_mul]
    nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg (loading υ ρ c j : ℝ))]

/-- The full source matrix is constant, with positive auxiliary rows and
fixed opposite answer loadings. This constructor reuses ConstantInstanceNoise. -/
def constantNoise {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ) (d : ℝ) (hd : |d|<3/5) :
    ConstantInstanceNoise (experiment G hG H hυ hρ d hd).mind where
  matrix := fun c j ↦ (loading υ ρ c j : ℝ)
  constant := by intro z; funext c j; change 1*(loading υ ρ c j : ℝ)=_; simp

/-- Every entering bank entry, both answer activities, and both value kinds
are the declared primitive preparation, with no history reset operation. -/
theorem experiment_start {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ) (d : ℝ) (hd : |d|<3/5) (ω : Ω) :
    ((experiment G hG H hυ hρ d hd).supportHistory ω).state 0=
      fun c ↦ ((table υ ρ).start c : ℝ) := by
  rw [physicalGlobal_state_zero]
  rfl

end
end MindFormal.LeadConfidence

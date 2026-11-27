import MindFormal.Run.SupportHistory
import Mathlib.Probability.Process.Stopping

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The completed original ground lets one remove a null exceptional set
already at the entering information. No conditional law is changed. -/
theorem full_measure_at_cut (E : StateExperiment Ω N n T Λ J)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂E.ground.μ,Q ω) :
    ∃ C : Set Ω,MeasurableSet[hτ.measurableSpace] C ∧ C=ᵐ[E.ground.μ] univ ∧
      ∀ ω ∈ C,Q ω := by
  have hn : E.ground.μ {ω | ¬ Q ω}=0 := ae_iff.mp hQ
  have hm0 : MeasurableSet[E.ground.filtration 0] {ω | ¬ Q ω} := E.completed _ hn
  have hm : MeasurableSet[hτ.measurableSpace] {ω | ¬ Q ω} :=
    (hτ.le_measurableSpace_of_const_le (i := 0) fun _ ↦ bot_le) _ hm0
  have hmc : MeasurableSet[hτ.measurableSpace] {ω | Q ω} := by
    simpa only [Set.compl_ofPred,not_not] using hm.compl
  refine ⟨{ω | Q ω},hmc,?_,fun _ h ↦ h⟩
  filter_upwards [hQ] with ω hω
  apply propext
  simp only [Set.mem_univ,iff_true]
  exact hω

end
end MindFormal.A695LogicPaper.PrivatePaper

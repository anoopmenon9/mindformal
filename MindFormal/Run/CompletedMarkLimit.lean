import MindFormal.Run.CompletedMarkRows
import MindFormal.Tools.VaryingProbability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology VaryingProbability
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "P" => W.program admission constant complete start

/-- Convergence of full entering laws against bounded reads gives the
native completed free-mark limit when its limiting free mass is positive.
No invariance is inferred from frequencies or imposed on a preparation. -/
theorem completed_price_tendsto {ι : Type*} {l : Filter ι}
    (H : ℝ≥0) (participants : List A)
    (π : ι → Measure (P H).State) [∀ t, IsProbabilityMeasure (π t)]
    (π₀ : Measure (P H).State) [IsProbabilityMeasure π₀]
    (converges : ReadsTendsto π π₀ l)
    {R C : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    [DecidableEq C] (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark)
    (free : R → Bool) (read : R → C) (c : C)
    (positive : 0 < ∫ x,
      W.completedMarkRow admission constant complete start H participants mark free x ∂π₀) :
    Tendsto (fun t ↦
      (W.completedMarkedLaw admission constant complete start H participants (π t) mark hm).price
        free read c) l
      (𝓝 ((W.completedMarkedLaw admission constant complete start H participants π₀ mark hm).price
        free read c)) := by
  simp only [W.completed_price_eq_ratio, KernelPoisson.freeRatio]
  apply Tendsto.div _ _ (ne_of_gt positive)
  · exact converges _
      (W.completedMarkRow_measurable admission constant complete start H participants mark hm _)
      ⟨1, W.completedMarkRow_bound admission constant complete start H participants mark _⟩
  · exact converges _
      (W.completedMarkRow_measurable admission constant complete start H participants mark hm _)
      ⟨1, W.completedMarkRow_bound admission constant complete start H participants mark _⟩

end HomogeneousGroupWorld
end
end MindFormal

import MindFormal.Run.CompletedOccupation
import MindFormal.Run.ResidualBalance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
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

local notation "E" => W.group admission constant complete start
local notation "P" => W.program admission constant complete start
local notation "cut" => W.completionCut admission constant complete start
local notation "update" => W.completedUpdate admission constant complete start
local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E

/-- The actual complete scalar equation at native completion. The own
driver is evaluated at the source-dependent completion, not at the deadline.
The activity regulator is retained. No increment equation is supplied. -/
theorem completed_coordinate_equation (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) (a : A)
    (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    ((update H participants p).1 a).1.val j - (p.1.1 a).1.val j =
      (∫ t in (0 : ℝ)..(cut H participants p : ℝ), ((P H).residual p).forcing a t j) +
        (P H).driver p.2 a (cut H participants p) j +
        ((P H).residual p).push a (cut H participants p) j := by
  have he := ((P H).residual p).coordinate_equation a (cut H participants p) j
  change ((P H).residual p).memberResponse ((P H).residual p).history a
    (cut H participants p) j - (p.1.1 a).1.val j = _
  rw [he]
  change (p.1.1 a).1.val j + _ + (P H).driver p.2 a (cut H participants p) j + _ -
    (p.1.1 a).1.val j = _
  ring

/-- In a settled native completed flow the expected sum of integrated
forcing, stopped own driver and regulator is zero. Only the entry's invariant
law and incoming first moment are needed. This theorem does not discard the
stopped driver or assert its centering. -/
theorem completed_full_increment_balance (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (invariant : W.completedKernel admission constant complete start H participants ∘ₘ π = π)
    (a : A) (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a))
    (h0 : Integrable (fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      (p.1.1 a).1.val j) (π.prod (E).freshLaw)) :
    (∫ p, (∫ t in (0 : ℝ)..(cut H participants p : ℝ),
      ((P H).residual p).forcing a t j) +
        (P H).driver p.2 a (cut H participants p) j +
        ((P H).residual p).push a (cut H participants p) j ∂(π.prod (E).freshLaw)) = 0 := by
  have hm : Measurable (fun z : (P H).State ↦ (z.1 a).1.val j) :=
    (measurable_pi_apply j).comp
      (measurable_subtype_coe.comp (((measurable_pi_apply a).comp measurable_fst).fst))
  exact (integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    (W.completed_coordinate_equation admission constant complete start H participants p a j).symm
      )).trans
      (W.completed_endpoint_balance admission constant complete start H participants π invariant
        (fun z ↦ (z.1 a).1.val j) hm h0)

end HomogeneousGroupWorld
end
end MindFormal

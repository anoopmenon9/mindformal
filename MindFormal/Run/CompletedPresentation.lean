import MindFormal.Run.CompletedMarkRows
import MindFormal.Tools.KernelDerivative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J] {G : EquationGround Ω J}

/-- Primitive data for a native completed model in a common retained
coordinate space. Every coordinate is retained through an equivalence.
The kernel, mark law and conditional rows are derived below, not fields.
The sampling is a finite measurable entering-state menu, including idle.
Changing this datum changes equations, world, returns, clocks and sampling. -/
structure CompletedPresentation (X : Type*) [MeasurableSpace X] where
  equations : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J
  world : HomogeneousGroupWorld equations G
  admission : ∀ a, InstanceAdmission (equations a)
  constant : ∀ a, ConstantInstanceNoise (equations a)
  complete : CompletedEquationGround G
  start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a)
  horizon : ℝ≥0
  participants : CompletionMenu
    (world.program admission constant complete start horizon).State A (horizon : ℝ)
  coordinates : X ≃ᵐ (world.program admission constant complete start horizon).State

namespace CompletedPresentation
variable {X : Type*} [MeasurableSpace X]
  (M : CompletedPresentation (A := A) (N := N) (n := n) (T := T) (Λ := Λ) (G := G) X)

abbrev program := M.world.program M.admission M.constant M.complete M.start M.horizon
abbrev Record := M.program.Record × ℝ≥0

/-- Native completed state kernel transported by all-state coordinates. -/
def kernel : Kernel X X :=
  Kernel.map (Kernel.comap
    (M.world.completedKernel M.admission M.constant M.complete M.start M.horizon M.participants)
    M.coordinates M.coordinates.measurable) M.coordinates.symm

instance kernel_markov : IsMarkovKernel M.kernel := by
  exact Kernel.IsMarkovKernel.map _ M.coordinates.symm.measurable

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- The finite law read from the native completed records. -/
def markedLaw (π : Measure X) [IsProbabilityMeasure π]
    (mark : M.Record → R) (hm : Measurable mark) : MarkedMass R :=
  M.world.completedMarkedLaw M.admission M.constant M.complete M.start M.horizon M.participants
    (π.map M.coordinates) mark hm

/-- Conditional native mark probability in common coordinates. -/
def row (mark : M.Record → R) (ok : R → Bool) : X → ℝ :=
  (M.world.completedMarkRow M.admission M.constant M.complete M.start M.horizon M.participants
    mark ok) ∘ M.coordinates

omit [Fintype R] in
theorem row_measurable [Finite R] (mark : M.Record → R) (hm : Measurable mark) (ok : R → Bool) :
    Measurable (M.row mark ok) :=
  (M.world.completedMarkRow_measurable M.admission M.constant M.complete M.start
    M.horizon M.participants mark hm ok).comp M.coordinates.measurable

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem row_bound (mark : M.Record → R) (ok : R → Bool) (x : X) :
    ‖M.row mark ok x‖ ≤ 1 :=
  M.world.completedMarkRow_bound M.admission M.constant M.complete M.start
    M.horizon M.participants mark ok (M.coordinates x)

/-- Native accepted mass in common full-state coordinates. -/
theorem accepted_eq_integral (π : Measure X) [IsProbabilityMeasure π]
    (mark : M.Record → R) (hm : Measurable mark) (ok : R → Bool) :
    (M.markedLaw π mark hm).accepted ok = ∫ x, M.row mark ok x ∂π := by
  unfold markedLaw
  rw [M.world.completed_accepted_eq_integral]
  exact integral_map M.coordinates.measurable.aemeasurable
    (M.world.completedMarkRow_measurable M.admission M.constant M.complete M.start
      M.horizon M.participants mark hm ok).aestronglyMeasurable

/-- Native finite-mark normalization in common full-state coordinates. -/
theorem price_eq_ratio (π : Measure X) [IsProbabilityMeasure π]
    (mark : M.Record → R) (hm : Measurable mark) (ok : R → Bool)
    {C : Type*} [DecidableEq C] (read : R → C) (c : C) :
    (M.markedLaw π mark hm).price ok read c = KernelPoisson.freeRatio π
      (M.row mark (fun r ↦ ok r && decide (read r = c))) (M.row mark ok) := by
  unfold markedLaw
  rw [M.world.completed_price_eq_ratio]
  unfold KernelPoisson.freeRatio row
  rw [integral_map M.coordinates.measurable.aemeasurable
      (M.world.completedMarkRow_measurable M.admission M.constant M.complete M.start
        M.horizon M.participants mark hm _).aestronglyMeasurable,
    integral_map M.coordinates.measurable.aemeasurable
      (M.world.completedMarkRow_measurable M.admission M.constant M.complete M.start
        M.horizon M.participants mark hm _).aestronglyMeasurable]
  rfl

end CompletedPresentation
end
end MindFormal

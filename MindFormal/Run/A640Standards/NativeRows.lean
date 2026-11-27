import MindFormal.Run.GroupsWorld.CompleteNative
import MindFormal.Run.MarkedRows
import MindFormal.Tools.KernelDerivative

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards.NativeRows
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {X Y R : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- A row is computed from the whole record kernel, before conditioning on
free encounters. It is never a supplied response probability. -/
def row (κ : Kernel X Y) (read : Y → R) (ok : R → Bool) (x : X) : ℝ :=
  ∫ y, if ok (read y) then (1 : ℝ) else 0 ∂κ x

omit [Fintype R] in
theorem row_measurable [Finite R] (κ : Kernel X Y) [IsMarkovKernel κ]
    (read : Y → R) (hr : Measurable read) (ok : R → Bool) :
    Measurable (row κ read ok) := by
  have hi := (measurable_of_countable (fun r ↦ if ok r then (1 : ℝ) else 0)).comp hr
  exact hi.stronglyMeasurable.integral_kernel.measurable

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem row_bound (κ : Kernel X Y) [IsMarkovKernel κ]
    (read : Y → R) (ok : R → Bool) (x : X) : ‖row κ read ok x‖ ≤ 1 := by
  simpa [row,measureReal_def] using norm_integral_le_of_norm_le_const
    (μ := κ x) (Filter.Eventually.of_forall
      (fun y ↦ by split_ifs <;> norm_num : ∀ y, ‖if ok (read y) then (1 : ℝ) else 0‖ ≤ 1))

def law (κ : Kernel X Y) [IsMarkovKernel κ] (π : Measure X) [IsProbabilityMeasure π]
    (read : Y → R) (hr : Measurable read) : MarkedMass R :=
  MarkedMass.ofLaw (κ ∘ₘ π) read hr

theorem accepted_integral (κ : Kernel X Y) [IsMarkovKernel κ]
    (π : Measure X) [IsProbabilityMeasure π]
    (read : Y → R) (hr : Measurable read) (ok : R → Bool) :
    (law κ π read hr).accepted ok = ∫ x, row κ read ok x ∂π := by
  rw [law,MarkedMass.ofLaw_accepted,Measure.comp_eq_comp_const_apply]
  exact Kernel.integral_comp (MinorizedInvariant.bounded_integrable _
    ((measurable_of_countable (fun r ↦ if ok r then (1 : ℝ) else 0)).comp hr)
    (C := 1) (fun y ↦ by split_ifs <;> norm_num))

theorem price_ratio (κ : Kernel X Y) [IsMarkovKernel κ]
    (π : Measure X) [IsProbabilityMeasure π]
    (read : Y → R) (hr : Measurable read) (ok : R → Bool)
    {C : Type*} [DecidableEq C] (act : R → C) (c : C) :
    (law κ π read hr).price ok act c =
      KernelPoisson.freeRatio π (row κ read (fun r ↦ ok r && decide (act r=c)))
        (row κ read ok) := by
  have he : (∑ r, if ok r ∧ act r=c then (law κ π read hr).mass r else 0) =
      (law κ π read hr).accepted (fun r ↦ ok r && decide (act r=c)) := by
    simp [MarkedMass.accepted]
  unfold MarkedMass.price KernelPoisson.freeRatio
  rw [he,accepted_integral,accepted_integral]

section Native
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : GroupsWorld.CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Construct the actual complete native encounter kernel. The retained
entering variable and stopping/deadline convention belong to the printed
protocol. The output contains the full physical path, actual floor push,
pointwise received inputs and both timed records, including missing marks.
No fresh-source solver or counterfactual-world extension is assumed. -/
def nativeKernel (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (entryBefore deadlineClosed : Bool) :
    Kernel X (GroupsWorld.OfferRecord A N n V Λ Unit) :=
  E.observed.offerKernel (Classical.choice E.observed.exists_inputCoding)
    enter entry exit (fun _ ↦ ()) entryBefore deadlineClosed

instance nativeKernel_markov (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (entryBefore deadlineClosed : Bool) :
    IsMarkovKernel (nativeKernel E enter entry exit entryBefore deadlineClosed) :=
  E.observed.offerKernel_probability _ enter entry exit (fun _ ↦ ()) _ _

/-- Exact joint identification with the original experiment. The declared
retained variable may contain the entire received past; no support-only
Markov assertion is made. Its further sufficient-state property, invariant
law and convergence remain the source's separate stationary hypotheses. -/
theorem nativeKernel_actual (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (he : Measurable enter) (ha : Measurable entry)
    (hb : Measurable exit) (entryBefore deadlineClosed : Bool) :
    (μ.map enter) ⊗ₘ nativeKernel E enter entry exit entryBefore deadlineClosed =
      μ.map (fun ω ↦ (enter ω,
        E.observed.offerRecord entry exit (fun _ ↦ ()) entryBefore deadlineClosed ω)) :=
  E.observed.offerKernel_jointlaw _ he ha hb measurable_const _ _

end Native
end
end MindFormal.A640Standards.NativeRows

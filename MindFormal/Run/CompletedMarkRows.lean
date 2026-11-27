import MindFormal.Run.CompletedOccupation
import MindFormal.Run.MarkedRows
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
local notation "record" => W.completedRecord admission constant complete start
local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E

variable {R : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- OM1's conditional native mark row, integrating the full completed
record over the original group's fresh sources, with all clocks retained. -/
def completedMarkRow (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (mark : (P H).Record × ℝ≥0 → R) (ok : R → Bool) : (P H).State → ℝ :=
  MarkedRows.row (E).freshLaw (mark ∘ record H participants) ok

omit [Fintype R] in
theorem completedMarkRow_measurable [Finite R] (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark) (ok : R → Bool) :
    Measurable (W.completedMarkRow admission constant complete start H participants mark ok) :=
  MarkedRows.row_measurable _
    (hm.comp (W.completedRecord_measurable admission constant complete start H participants)) ok

omit [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] in
theorem completedMarkRow_bound (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (mark : (P H).Record × ℝ≥0 → R) (ok : R → Bool) (x : (P H).State) :
    ‖W.completedMarkRow admission constant complete start H participants mark ok x‖ ≤ 1 :=
  MarkedRows.row_bound _ _ _ _

/-- The actual completed flag mass is its conditional row integrated
against the entering law. Invariance is unnecessary for this identity. -/
theorem completed_accepted_eq_integral (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark) (ok : R → Bool) :
    (W.completedMarkedLaw admission constant complete start H participants π mark hm).accepted ok =
      ∫ x, W.completedMarkRow admission constant complete start H participants mark ok x ∂π :=
  MarkedRows.accepted_eq_integral _ _ _ _

/-- OM1.1 and OM1.3 use exactly these native rows. The normalized marked
probability equals the free ratio on the full state, so the complete-state
response theorem applies without an extra row-identification premise. -/
theorem completed_price_eq_ratio (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark) (ok : R → Bool)
    {C : Type*} [DecidableEq C] (read : R → C) (c : C) :
    (W.completedMarkedLaw admission constant complete start H participants π mark hm).price
      ok read c =
      KernelPoisson.freeRatio π
        (W.completedMarkRow admission constant complete start H participants mark
          (fun r ↦ ok r && decide (read r = c)))
        (W.completedMarkRow admission constant complete start H participants mark ok) :=
  MarkedRows.price_eq_ratio _ _ _ _ _ _

end HomogeneousGroupWorld
end
end MindFormal

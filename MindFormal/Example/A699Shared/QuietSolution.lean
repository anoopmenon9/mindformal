import MindFormal.Example.AstraCarried.NativeContinuation
import MindFormal.Example.AstraCarried.Coefficients
import MindFormal.Tools.A699Shared.ScalarChange
import MindFormal.Run.PhysicalSolverMeasurability
import MindFormal.Run.A699Shared.FixedPermutation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried AccessibleOutcome
open scoped NNReal
variable {N : ℕ}

def quietDriver (e : ℝ) (H : ℝ≥0) (w : Sources N 1 → C(Icc (0 : ℝ≥0) H, ℝ)) :
    C(HorizonTime H, CoholdingExample.State N) :=
  ⟨fun t ↦ noisyInclusion (fun j ↦ loadedCompactPath e H (w j) t), by
    apply continuous_pi
    intro c
    rcases c with ij | (i | (iba | il))
    · exact (loadedCompactPath e H (w (.inl ij))).continuous
    · exact (loadedCompactPath e H (w (.inr (.inl i)))).continuous
    · exact (loadedCompactPath e H (w (.inr (.inr iba)))).continuous
    · exact continuous_const⟩

theorem quietDriver_zero (e : ℝ) (H : ℝ≥0)
    (w : Sources N 1 → C(Icc (0 : ℝ≥0) H, ℝ)) :
    quietDriver e H w ⟨0,le_rfl,H.coe_nonneg⟩ = 0 := by
  funext c
  rcases c with ij | (i | (iba | il)) <;>
    simp [quietDriver, noisyInclusion, loadedCompactPath_zero]

theorem quietDriver_measurable (e : ℝ) (H : ℝ≥0) :
    Measurable (quietDriver (N := N) e H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro c
  have hm (j : Sources N 1) :
      Measurable (fun w : Sources N 1 → C(Icc (0 : ℝ≥0) H, ℝ) ↦
        loadedCompactPath e H (w j) t) :=
    (ContinuousMap.measurable_eval t).comp
      ((loadedCompactPath_measurable e H).comp (measurable_pi_apply j))
  rcases c with ij | (i | (iba | il))
  · exact hm (.inl ij)
  · exact hm (.inr (.inl i))
  · exact hm (.inr (.inr iba))
  · exact measurable_const

theorem quiet_solution_exists (C : Calendar N) (P : Parameters) (e : ℝ) (H : ℝ≥0)
    (w : Sources N 1 → C(Icc (0 : ℝ≥0) H, ℝ)) :
    ∃! x : C(HorizonTime H, CoholdingExample.State N),
      PhysicalFixedSolution H.coe_nonneg (coefficients N P 1) C.input (fun _ ↦ 0)
        0 (quietDriver e H w) x := by
  apply physicalDrift_nonexplosion _ (coefficientRegular N P)
    (fun _ ↦ by change (0 : ℝ) ≤ P.rate; exact_mod_cast P.rate_pos.le)
    H.coe_nonneg C.bound.coe_nonneg C.input (fun _ ↦ 0) C.measurable measurable_const
    (fun t _ ↦ C.bounded t) (fun t _ ↦ C.nonnegative t)
    (by intro t ht i; simp) 0 (by constructor <;> intro i <;> simp [mindActivity,mindTrace])
    (quietDriver e H w) (quietDriver_zero e H w)
  intro t i l
  rfl

def quietSolution (C : Calendar N) (P : Parameters) (e : ℝ) (H : ℝ≥0)
    (w : Sources N 1 → C(Icc (0 : ℝ≥0) H, ℝ)) :
    C(HorizonTime H, CoholdingExample.State N) :=
  (quiet_solution_exists C P e H w).choose

theorem quietSolution_spec (C : Calendar N) (P : Parameters) (e : ℝ) (H : ℝ≥0)
    (w : Sources N 1 → C(Icc (0 : ℝ≥0) H, ℝ)) :
    PhysicalFixedSolution H.coe_nonneg (coefficients N P 1) C.input (fun _ ↦ 0)
      0 (quietDriver e H w) (quietSolution C P e H w) :=
  (quiet_solution_exists C P e H w).choose_spec.1

theorem quietSolution_unique (C : Calendar N) (P : Parameters) (e : ℝ) (H : ℝ≥0)
    (w : Sources N 1 → C(Icc (0 : ℝ≥0) H, ℝ))
    (x : C(HorizonTime H, CoholdingExample.State N))
    (hx : PhysicalFixedSolution H.coe_nonneg (coefficients N P 1) C.input (fun _ ↦ 0)
      0 (quietDriver e H w) x) : x = quietSolution C P e H w :=
  (quiet_solution_exists C P e H w).choose_spec.2 x hx

/-- The full positive-gain solution is a measurable function of all
original compact noise paths. No measurable response is assumed. The
quiet focus is a proved feature of the actual instance; action records
are still produced and the action-independent physical calendar remains. -/
theorem quietSolution_measurable (C : Calendar N) (P : Parameters) (e : ℝ) (H : ℝ≥0) :
    Measurable (quietSolution C P e H) := by
  apply physicalFixedSolution_measurable _ (coefficientRegular N P) H.coe_nonneg
    (fun _ ↦ C.input) (fun _ _ ↦ 0) (C.measurable.comp measurable_snd) measurable_const
    (fun _ ↦ ⟨C.bound,C.bound.coe_nonneg,fun t _ ↦ C.bounded t⟩)
    (fun _ t _ ↦ C.nonnegative t) (by intro z t ht i; simp)
    (fun _ ↦ 0) (quietDriver e H) (quietSolution C P e H) measurable_const
    (quietDriver_measurable e H) (quietSolution_spec C P e H)

end
end MindFormal.A699Shared

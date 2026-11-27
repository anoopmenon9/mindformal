import MindFormal.Run.CompletedDriver
import MindFormal.Run.CurrentWriters
import MindFormal.Tools.DurationMoment
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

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
local notation "occ" => W.completedOccupation admission constant complete start
local notation "state" => W.stateAt admission constant complete start
local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E

/-- Expected time integral of a current-state read through native
completion, before division by the mean duration. -/
def completedTimeRead (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State)
    (f : (P H).State → ℝ) : ℝ :=
  ∫ p, ∫ t in Ico 0 ((P H).stepDuration participants p : ℝ),
    f (state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) ∂volume ∂(π.prod (E).freshLaw)

/-- The actual ordinary-floor push at native completion. -/
def completedPush (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (a : A)
    (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a))
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) : ℝ :=
  ((P H).residual p).push a (cut H participants p) j

/-- Expected ordinary-floor push per unit expected completion time. -/
def completedPushRate (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) (a : A)
    (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) : ℝ :=
  (DurationOccupation.mean (π.prod (E).freshLaw)
    ((P H).stepDuration participants)).toReal⁻¹ *
      ∫ p, W.completedPush admission constant complete start H participants a j p
        ∂(π.prod (E).freshLaw)

/-- Every original scalar regulator is nonnegative, and is zero off the
activity coordinates, by the ordinary-floor equation itself. -/
theorem completedPush_nonnegative (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (a : A)
    (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) (p) :
    0 ≤ W.completedPush admission constant complete start H participants a j p := by
  unfold completedPush ResidualGroupData.push
  split_ifs
  · exact (floorReflection_nonnegative _ _).1
  · exact le_rfl

/-- The native floor-push rate is nonnegative for every entering measure;
the balance application separately requires its displayed finite moment. -/
theorem completedPushRate_nonnegative (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) (a : A)
    (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    0 ≤ W.completedPushRate admission constant complete start H participants π a j :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg (W.completedPush_nonnegative admission constant complete start
      H participants a j))

/-- The entry's occupation moment gives the integrable time read and
OM1.1's signed normalization. Finite mean follows from the native deadline. -/
theorem completedTimeRead_moment (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (positive : DurationOccupation.mean (π.prod (E).freshLaw)
      ((P H).stepDuration participants) ≠ 0)
    (f : (P H).State → ℝ) (hf : Integrable f (occ H participants π)) :
    Integrable (fun p ↦ ∫ t in Ico 0 ((P H).stepDuration participants p : ℝ),
      f (state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) ∂volume) (π.prod (E).freshLaw) ∧
    (∫ z, f z ∂occ H participants π) =
      (DurationOccupation.mean (π.prod (E).freshLaw)
        ((P H).stepDuration participants)).toReal⁻¹ *
          W.completedTimeRead admission constant complete start H participants π f := by
  have hfin := DurationOccupation.mean_ne_top (π.prod (E).freshLaw)
    ((P H).stepDuration participants) H fun p ↦ by
      simpa only [Real.toNNReal_coe] using (P H).stepDuration_le participants p
  exact (DurationOccupation.occupation_moment _
    ((P H).stepDuration_measurable participants)
    (W.stateAt_projected_measurable admission constant complete start H)
    positive hfin f hf).2

/-- The expected time integral equals mean duration times its occupation
mean, under exactly the displayed finite moment and positive-duration hold. -/
theorem completedTimeRead_eq (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (positive : DurationOccupation.mean (π.prod (E).freshLaw)
      ((P H).stepDuration participants) ≠ 0)
    (f : (P H).State → ℝ) (hf : Integrable f (occ H participants π)) :
    W.completedTimeRead admission constant complete start H participants π f =
      (DurationOccupation.mean (π.prod (E).freshLaw)
        ((P H).stepDuration participants)).toReal * (∫ z, f z ∂occ H participants π) := by
  have hfin := DurationOccupation.mean_ne_top (π.prod (E).freshLaw)
    ((P H).stepDuration participants) H fun p ↦ by
      simpa only [Real.toNNReal_coe] using (P H).stepDuration_le participants p
  rw [(W.completedTimeRead_moment admission constant complete start H participants π
    positive f hf).2, ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨positive,hfin⟩),
      one_mul]

/-- The native deadline makes the positive mean duration a positive real. -/
theorem completedMean_positive (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (positive : DurationOccupation.mean (π.prod (E).freshLaw)
      ((P H).stepDuration participants) ≠ 0) :
    0 < (DurationOccupation.mean (π.prod (E).freshLaw)
      ((P H).stepDuration participants)).toReal := by
  apply ENNReal.toReal_pos positive
  exact DurationOccupation.mean_ne_top (π.prod (E).freshLaw)
    ((P H).stepDuration participants) H fun p ↦ by
      simpa only [Real.toNNReal_coe] using (P H).stepDuration_le participants p

/-- Centering the actual stopped driver in the stationary coordinate
identity leaves expected native drift plus actual floor push equal to zero.
The incoming first moment, occupation drift moment and finite push are the
entry's holds; neither centering nor a restart is a premise. -/
theorem completed_drift_time_balance (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (invariant : W.completedKernel admission constant complete start H participants ∘ₘ π = π)
    (positive : DurationOccupation.mean (π.prod (E).freshLaw)
      ((P H).stepDuration participants) ≠ 0)
    (a : A) (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a))
    (h0 : Integrable (fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      (p.1.1 a).1.val j) (π.prod (E).freshLaw))
    (hf : Integrable (fun z ↦ W.currentDrift z a j) (occ H participants π))
    (hp : Integrable (W.completedPush admission constant complete start H participants a j)
      (π.prod (E).freshLaw)) :
    W.completedTimeRead admission constant complete start H participants π
      (fun z ↦ W.currentDrift z a j) +
        (∫ p, W.completedPush admission constant complete start H participants a j p
          ∂(π.prod (E).freshLaw)) = 0 := by
  have hd := W.completed_driver_mean admission constant complete start H participants π a j
  have hf' := (W.completedTimeRead_moment admission constant complete start H participants π
    positive (fun z ↦ W.currentDrift z a j) hf).1
  have he := W.completed_full_increment_balance admission constant complete start H participants
    π invariant a j h0
  simp_rw [W.completedForcing_integral_eq admission constant complete start H participants] at he
  change (∫ p, (∫ t in Ico 0 ((P H).stepDuration participants p : ℝ),
      W.currentDrift (state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) a j ∂volume) +
        (P H).driver p.2 a (cut H participants p) j +
        W.completedPush admission constant complete start H participants a j p
          ∂(π.prod (E).freshLaw)) = 0 at he
  have hadd := integral_add (hf'.add hd.1) hp
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add hf' hd.1, hd.2, add_zero] at he
  exact he

/-- The original occupation writer balances the floor push rate for
all coordinates. Each subsequent line unfolds a specific original writer. -/
theorem completed_drift_occupation_balance (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (invariant : W.completedKernel admission constant complete start H participants ∘ₘ π = π)
    (positive : DurationOccupation.mean (π.prod (E).freshLaw)
      ((P H).stepDuration participants) ≠ 0)
    (a : A) (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a))
    (h0 : Integrable (fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      (p.1.1 a).1.val j) (π.prod (E).freshLaw))
    (hf : Integrable (fun z ↦ W.currentDrift z a j) (occ H participants π))
    (hp : Integrable (W.completedPush admission constant complete start H participants a j)
      (π.prod (E).freshLaw)) :
    (∫ z, W.currentDrift z a j ∂occ H participants π) +
      W.completedPushRate admission constant complete start H participants π a j = 0 := by
  rw [(W.completedTimeRead_moment admission constant complete start H participants π
    positive _ hf).2, completedPushRate, ← mul_add,
    W.completed_drift_time_balance admission constant complete start H participants π
      invariant positive a j h0 hf hp, mul_zero]

end HomogeneousGroupWorld
end
end MindFormal

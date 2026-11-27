import MindFormal.Run.CompletedBalance
import MindFormal.Tools.DurationIntegral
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
local notation "state" => W.stateAt admission constant complete start
local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E

/-- OM1.1 for signed integrable reads on the original completed occupation.
The displayed absolute occupation moment is the only extra analytic hold. -/
theorem completedOccupation_integral (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (f : (P H).State → ℝ) (hf : Measurable f)
    (hi : Integrable (fun q ↦ f (state H q.1
      (Set.projIcc 0 (H : ℝ) H.coe_nonneg q.2)))
      (DurationOccupation.timeMeasure (π.prod (E).freshLaw)
        ((P H).stepDuration participants))) :
    (∫ z, f z ∂W.completedOccupation admission constant complete start H participants π) =
      (DurationOccupation.mean (π.prod (E).freshLaw)
        ((P H).stepDuration participants)).toReal⁻¹ *
        ∫ p, ∫ t in Ico 0 ((P H).stepDuration participants p : ℝ),
          f (state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) ∂volume
            ∂(π.prod (E).freshLaw) :=
  DurationOccupation.occupation_integral _ ((P H).stepDuration_measurable participants)
    (W.stateAt_projected_measurable admission constant complete start H) f hf hi

/-- D4 has zero integrated trace drift under an invariant completed flow.
The zero trace driver and absence of trace reflection are derived from the
admitted equations. No stopped-driver centering premise is used. -/
theorem completed_trace_time_balance (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (invariant : W.completedKernel admission constant complete start H participants ∘ₘ π = π)
    (a : A) (i : Fin (N a)) (l : Λ a)
    (h0 : Integrable (fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      mindTrace (p.1.1 a).1.val i l) (π.prod (E).freshLaw)) :
    (∫ p, (∫ t in (0 : ℝ)..(cut H participants p : ℝ),
      mindActivity ((state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)).1 a).1.val i -
        mindTrace ((state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)).1 a).1.val i l)
        ∂(π.prod (E).freshLaw)) = 0 := by
  have he := W.completed_full_increment_balance admission constant complete start H participants
    π invariant a (.inr (.inr (.inr (i,l)))) h0
  have hz (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) :=
    (P H).driver_trace p.2 a (cut H participants p) i l
  change ∀ p, (P H).driver p.2 a (cut H participants p) (.inr (.inr (.inr (i,l)))) = 0 at hz
  simp only [hz, ResidualGroupData.push, mindFloor, Sum.elim_inr,
    Bool.false_eq_true, ite_false, add_zero] at he
  change (∫ p, (∫ t in (0 : ℝ)..(cut H participants p : ℝ),
    (I a).rate l * (mindActivity ((state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)).1 a).1.val i -
      mindTrace ((state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)).1 a).1.val i l))
      ∂(π.prod (E).freshLaw)) = 0 at he
  simp_rw [intervalIntegral.integral_const_mul] at he
  rw [integral_const_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt ((admission a).rate_positive l))

/-- OM1.2's trace equality in the actual duration occupation. The entering
trace first moment and absolute activity/trace occupation moments are the
entry's moment holds. All moving coordinates and native event times remain. -/
theorem completed_trace_occupation_balance (H : ℝ≥0)
    (participants : CompletionMenu (P H).State A (H : ℝ))
    (π : Measure (P H).State) [IsProbabilityMeasure π]
    (invariant : W.completedKernel admission constant complete start H participants ∘ₘ π = π)
    (positive : DurationOccupation.mean (π.prod (E).freshLaw)
      ((P H).stepDuration participants) ≠ 0)
    (a : A) (i : Fin (N a)) (l : Λ a)
    (h0 : Integrable (fun p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ)) ↦
      mindTrace (p.1.1 a).1.val i l) (π.prod (E).freshLaw))
    (hx : Integrable (fun q ↦ mindActivity
      ((state H q.1 (Set.projIcc 0 (H : ℝ) H.coe_nonneg q.2)).1 a).1.val i)
      (DurationOccupation.timeMeasure (π.prod (E).freshLaw)
        ((P H).stepDuration participants)))
    (hr : Integrable (fun q ↦ mindTrace
      ((state H q.1 (Set.projIcc 0 (H : ℝ) H.coe_nonneg q.2)).1 a).1.val i l)
      (DurationOccupation.timeMeasure (π.prod (E).freshLaw)
        ((P H).stepDuration participants))) :
    (∫ z, mindTrace (z.1 a).1.val i l
      ∂W.completedOccupation admission constant complete start H participants π) =
    ∫ z, mindActivity (z.1 a).1.val i
      ∂W.completedOccupation admission constant complete start H participants π := by
  let μ := W.completedOccupation admission constant complete start H participants π
  let f : (P H).State → ℝ := fun z ↦ mindActivity (z.1 a).1.val i
  let g : (P H).State → ℝ := fun z ↦ mindTrace (z.1 a).1.val i l
  have hm (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
      Measurable (fun z : (P H).State ↦ (z.1 a).1.val j) :=
    (measurable_pi_apply j).comp
      (measurable_subtype_coe.comp (((measurable_pi_apply a).comp measurable_fst).fst))
  have hf : Measurable f := hm _
  have hg : Measurable g := hm _
  have hmap := W.stateAt_projected_measurable admission constant complete start H
  have hif : Integrable f μ :=
    ((integrable_map_measure hf.aestronglyMeasurable hmap.aemeasurable).mpr hx).smul_measure
      (ENNReal.inv_ne_top.mpr positive)
  have hig : Integrable g μ :=
    ((integrable_map_measure hg.aestronglyMeasurable hmap.aemeasurable).mpr hr).smul_measure
      (ENNReal.inv_ne_top.mpr positive)
  have he := W.completedOccupation_integral admission constant complete start H participants π
    (fun z ↦ f z - g z) (hf.sub hg) (hx.sub hr)
  have ht := W.completed_trace_time_balance admission constant complete start H participants
    π invariant a i l h0
  simp_rw [intervalIntegral.integral_of_le (cut H participants _).property.1,
    ← integral_Ico_eq_integral_Ioc] at ht
  change (∫ p, ∫ t in Ico 0 ((P H).stepDuration participants p : ℝ),
    f (state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) -
      g (state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) ∂volume
      ∂(π.prod (E).freshLaw)) = 0 at ht
  rw [ht, mul_zero] at he
  change (∫ z, f z - g z ∂μ) = 0 at he
  rw [integral_sub hif hig] at he
  exact (sub_eq_zero.mp he).symm

end HomogeneousGroupWorld
end
end MindFormal

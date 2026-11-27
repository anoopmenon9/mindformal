import MindFormal.Example.AstraCarried.ReferenceWindow
import MindFormal.Example.AstraCarried.CalendarTrace
import MindFormal.Example.AstraCarried.CalendarDrift
import MindFormal.Tools.ReceiptTiming.ReferenceReflection

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N : ℕ}

def Calendar.constant (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) : Calendar N where
  input := fun _ ↦ U
  measurable := measurable_const
  bound := ‖U‖₊
  bounded := fun _ ↦ le_rfl
  nonnegative := fun _ i ↦ hU i

def heldTarget (W : RelationBank N) (U x : Fin N → ℝ) (i : Fin N) : ℝ :=
  normalizedTarget (17 / 1000) (1 / 10)
    (fun j ↦ max (U j + ∑ k, W (j,k) * x k) 0) i

theorem heldTarget_continuous (W : RelationBank N) (U : Fin N → ℝ) (i : Fin N) :
    Continuous (fun x ↦ heldTarget W U x i) := by
  have hden (x : Fin N → ℝ) :
      pool (17 / 1000) (fun j ↦ max (U j + ∑ k, W (j,k) * x k) 0) ≠ 0 :=
    (pool_pos _ _ (by norm_num) (fun j ↦ le_max_right _ _)).ne'
  unfold heldTarget normalizedTarget
  apply Continuous.max _ continuous_const
  apply Continuous.sub _ continuous_const
  apply Continuous.div _ _ hden
  · fun_prop
  · unfold pool
    fun_prop

/-- A lifted activity comparison carries arbitrary entering traces and
solves full III and D4. II is frozen only in the explicitly priced
zero-gain comparison used by `native_comparison`. -/
def activityLift (P : Parameters) (W : RelationBank N) (r : Fin N → ℝ)
    (x : ℝ → Fin N → ℝ) (t : ℝ) : CoholdingExample.State N
  | .inl ij => W ij
  | .inr (.inl i) => x t i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr il)) => expConv P.rate (r il.1) (fun s ↦ x s il.1) t

theorem activityLift_continuous (P : Parameters) (W : RelationBank N) (r : Fin N → ℝ)
    {x : ℝ → Fin N → ℝ} (hx : Continuous x) : Continuous (activityLift P W r x) := by
  apply continuous_pi
  intro c
  rcases c with ij | (i | (iba | il))
  · exact continuous_const
  · exact (continuous_apply i).comp hx
  · exact continuous_const
  · exact continuous_iff_continuousAt.mpr fun t ↦
      (expConv_hasDerivAt_continuous ((continuous_apply il.1).comp hx) _ _ t).continuousAt

theorem activityLift_physical (P : Parameters) (W : RelationBank N) (r : Fin N → ℝ)
    (hr : ∀ i, 0 ≤ r i) {x : ℝ → Fin N → ℝ} (_hx : Continuous x)
    (hxn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) {t : ℝ} (ht : 0 ≤ t) :
    PhysicalMindState (activityLift P W r x t) := by
  refine ⟨hxn t ht, ?_⟩
  intro i l
  change 0 ≤ expConv P.rate (r i) (fun s ↦ x s i) t
  unfold expConv
  have hrate : (0 : ℝ) ≤ (P.rate : ℝ) := by exact_mod_cast P.rate_pos.le
  apply mul_nonneg (Real.exp_pos _).le
  apply add_nonneg (hr i)
  apply mul_nonneg hrate
  apply intervalIntegral.integral_nonneg ht
  intro s hs
  exact mul_nonneg (Real.exp_pos _).le (hxn s hs.1 i)

theorem activityLift_drift (P : Parameters) (W : RelationBank N) (r : Fin N → ℝ)
    (x : ℝ → Fin N → ℝ) (U : Fin N → ℝ) (t : ℝ) :
    assembledDrift (gainComparison (coefficients N P 1) 0) U 0 (activityLift P W r x t) =
      fun c ↦ match c with
      | .inl _ => 0
      | .inr (.inl i) => (P.ν : ℝ) * (heldTarget W U (x t) i - x t i)
      | .inr (.inr (.inl _)) => 0
      | .inr (.inr (.inr il)) => (P.rate : ℝ) *
          (x t il.1 - expConv P.rate (r il.1) (fun s ↦ x s il.1) t) := by
  have hi : assembledInputs (gainComparison (coefficients N P 1) 0) U 0
      (activityLift P W r x t) = fun j ↦ max (U j + ∑ k, W (j,k) * x t k) 0 := by
    funext j
    simp [assembledInputs, rawInput, gainComparison, CoholdingExample.coefficients_transform,
      CoholdingExample.coefficients_drive, CoholdingExample.coefficients_residue,
      mindActivity, mindRelation, activityLift]
  ext c
  rcases c with ij | (i | (iba | il))
  · simp [assembledDrift, gainComparison]
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hi]
    change (coefficients N P 1).activity.ν *
      (normalizedTarget (coefficients N P 1).activity.σ (coefficients N P 1).activity.g _ i -
        x t i) = _
    rw [coefficients_nu, coefficients_sigma, coefficients_g]
    rfl
  · simp [assembledDrift, gainComparison, CoholdingExample.coefficients_response,
      assembledResidual, CoholdingExample.coefficients_reward, mindValue, activityLift]
  · rfl

theorem activityLift_forcing_continuous (P : Parameters) (W : RelationBank N)
    (r : Fin N → ℝ) {x : ℝ → Fin N → ℝ} (hx : Continuous x) (U : Fin N → ℝ) :
    Continuous (fun t ↦ assembledDrift (gainComparison (coefficients N P 1) 0)
      U 0 (activityLift P W r x t)) := by
  simp_rw [activityLift_drift]
  apply continuous_pi
  intro c
  rcases c with ij | (i | (iba | il))
  · exact continuous_const
  · exact continuous_const.mul (((heldTarget_continuous W U i).comp hx).sub
      ((continuous_apply i).comp hx))
  · exact continuous_const
  · exact continuous_const.mul (((continuous_apply il.1).comp hx).sub
      (continuous_iff_continuousAt.mpr fun t ↦
        (expConv_hasDerivAt_continuous ((continuous_apply il.1).comp hx) _ _ t).continuousAt))

/-- Embedding a proved activity equation into the complete reference.
The activity equation is an internal interface; source consumers derive
it from their phase-line solution and instantiate this theorem. -/
theorem activityLift_solution (P : Parameters) (W : RelationBank N) (r : Fin N → ℝ)
    (hr : ∀ i, 0 ≤ r i) {x : ℝ → Fin N → ℝ} (hx : Continuous x)
    (hxn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) (U : Fin N → ℝ)
    (he : ∀ t, 0 ≤ t → ∀ i, x t i = x 0 i + ∫ s in (0 : ℝ)..t,
      (P.ν : ℝ) * (heldTarget W U (x s) i - x s i)) (H : ℝ≥0) :
    let y : C(HorizonTime (H : ℝ), CoholdingExample.State N) :=
      ⟨fun t ↦ activityLift P W r x t,
        (activityLift_continuous P W r hx).comp continuous_subtype_val⟩
    PhysicalFixedSolution H.coe_nonneg (gainComparison (coefficients N P 1) 0)
      (fun _ ↦ U) (fun _ ↦ 0) (activityLift P W r x 0) 0 y := by
  intro y
  let f := fun t ↦ assembledDrift (gainComparison (coefficients N P 1) 0)
    U 0 (activityLift P W r x t)
  have hfc : Continuous f := activityLift_forcing_continuous P W r hx U
  have hfi : IntervalIntegrable f volume 0 (H : ℝ) := hfc.intervalIntegrable 0 (H : ℝ)
  have hye (t : HorizonTime (H : ℝ)) : y t = activityLift P W r x 0 + ∫ s in (0 : ℝ)..t, f s := by
    ext c
    have hi := (ContinuousLinearMap.proj c : CoholdingExample.State N →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (μ := volume) (hfc.intervalIntegrable 0 (t : ℝ))
    change y t c = activityLift P W r x 0 c + (∫ s in (0 : ℝ)..(t : ℝ), f s) c
    change (∫ s in (0 : ℝ)..(t : ℝ), f s c) =
      (∫ s in (0 : ℝ)..(t : ℝ), f s) c at hi
    rw [← hi]
    simp only [f, activityLift_drift]
    rcases c with ij | (i | (iba | il))
    · simp [y, activityLift]
    · exact he t t.2.1 i
    · simp [y, activityLift]
    · have hh := (expConv_integral (ν := (P.rate : ℝ)) (x₀ := r il.1) t.2.1
        (((continuous_apply il.1).comp hx).intervalIntegrable 0 (t : ℝ))).2
        0 t le_rfl t.2.1 le_rfl
      change expConv P.rate (r il.1) (fun s ↦ x s il.1) t =
        expConv P.rate (r il.1) (fun s ↦ x s il.1) 0 + _
      simpa only [Function.comp_def, add_comm] using (sub_eq_iff_eq_add.mp hh)
  have hflo (t : HorizonTime (H : ℝ)) (c : CoordinateIndex (Fin N) 1 Unit Unit)
      (hc : mindFloor c = true) : 0 ≤ y t c := by
    rcases c with ij | (i | (iba | il)) <;> simp only [mindFloor] at hc
    · exact Bool.noConfusion hc
    · exact hxn t t.2.1 i
    · exact Bool.noConfusion hc
    · exact Bool.noConfusion hc
  have href := ReceiptTiming.integral_reference_reflected H.coe_nonneg mindFloor f hfi
    (activityLift P W r x 0) y hye hflo
  let g := fun t ↦ assembledDrift (gainComparison (coefficients N P 1) 0) U 0
    (y.IccExtend H.coe_nonneg t)
  have hfg : EqOn f g (Icc 0 (H : ℝ)) := by
    intro t ht
    dsimp only [g]
    rw [show y.IccExtend H.coe_nonneg t = y ⟨t, ht⟩ from Set.IccExtend_val _ y ⟨t, ht⟩]
    rfl
  have hgi : IntervalIntegrable g volume 0 (H : ℝ) := hfi.congr (by
    intro t ht
    rw [uIoc_of_le H.coe_nonneg] at ht
    exact hfg ⟨ht.1.le, ht.2⟩)
  exact ⟨rfl, fun t ↦ activityLift_physical P W r hr hx hxn t.2.1, hgi,
    (reflectedForcing_congr_on H.coe_nonneg mindFloor f g hfi hgi
      (activityLift P W r x 0) 0 hfg).symm.trans href⟩

theorem referencePath_eq_activityLift (P : Parameters) (W : RelationBank N)
    (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) {x : ℝ → Fin N → ℝ} (hx : Continuous x)
    (hxn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i)
    (he : ∀ t, 0 ≤ t → ∀ i, x t i = x 0 i + ∫ s in (0 : ℝ)..t,
      (P.ν : ℝ) * (heldTarget W U (x s) i - x s i)) (H : ℝ≥0) :
    let z : PhysicalState N 1 Unit Unit :=
      ⟨activityLift P W r x 0, activityLift_physical P W r hr hx hxn le_rfl⟩
    ∀ t, referencePath (Calendar.constant U hU) P z H t = activityLift P W r x t := by
  intro z
  let C := Calendar.constant U hU
  let y : C(HorizonTime (H : ℝ), CoholdingExample.State N) :=
    ⟨fun t ↦ activityLift P W r x t,
      (activityLift_continuous P W r hx).comp continuous_subtype_val⟩
  have hy := activityLift_solution P W r hr hx hxn U he H
  have hz := referencePath_solution C P z H
  obtain ⟨w, _, hu⟩ := physicalDrift_nonexplosion
    (gainComparison (coefficients N P 1) 0)
    (gainComparison_regular _ (coefficientRegular N P) 0)
    (fun _ ↦ by change (0 : ℝ) ≤ (P.rate : ℝ); exact_mod_cast P.rate_pos.le)
    H.coe_nonneg C.bound.coe_nonneg C.input (fun _ ↦ 0) C.measurable measurable_const
    (fun s _ ↦ C.bounded s) (fun s _ j ↦ C.nonnegative s j)
    (by intro s hs j; simp) z.val z.property 0 rfl (by intro s j l; rfl)
  have heq := (hu (referencePath C P z H) hz).trans (hu y hy).symm
  intro t
  exact congrArg (fun q ↦ q t) heq

end
end MindFormal.AstraCarried

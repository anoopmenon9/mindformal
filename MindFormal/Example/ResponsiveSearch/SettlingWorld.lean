import MindFormal.Example.ResponsiveSearch.SettlingMind
import MindFormal.Equations.PassageContinuation
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The source's negative action bar forces native acts at every release;
only their received count determines the alternating returned presentation. -/
namespace MindFormal.ResponsiveSearch.Settling
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal

set_option maxHeartbeats 800000 in
-- Elaborating the full admitted world retains all primitive read fields.
/-- The same one-content primitives are admitted at every positive noise level. -/
def world {Ω : Type*} [MeasurableSpace Ω] (χ : ℝ) (G : EquationGround Ω Coord) :
    ConstructedWorld (mind χ (-3/100)) G := by
  have hm : Measurable (fun p : ℝ × FiniteActionHistory (Fin 1) ↦
      input (actionPast p.1 p.2)) := input_measurable.comp actionPast_measurable
  refine {
    world := fun _ h _ ↦ input h
    causal := { joint := ?_, history_progressive := ?_, common_bound := ?_ }
    nonnegative := fun _ _ _ _ _ i ↦ (show (0:ℝ) ≤ 1 by norm_num).trans (input_bounds _ i).1
    off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i)) }
  · exact hm.comp (((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
      (measurable_subtype_coe.comp measurable_fst.snd)))
  · intro H
    exact hm.comp (((measurable_coe_nnreal_real.comp
      (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
      (measurable_subtype_coe.comp measurable_fst.snd)))
  · exact Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨4,by norm_num,fun _ _ ↦ input_norm _⟩

/-- A deterministic native comparison with the same admitted positive-noise
mind's drift and the act-count world, retaining all coordinates. -/
def referenceData : PhysicalGlobalData 1 2 Unit Unit where
  data := (mind 1 (-3/100)).drift
  regular := canonicalPresence_regular_of_primitives _
    (regular (by norm_num : (0:ℝ)<1) (-3/100))
    (admission (by norm_num : (0:ℝ)<1) (-3/100)).presence_derivative_lipschitz
  rate_nonneg := fun l ↦ (admission (by norm_num : (0:ℝ)<1) (-3/100)).rate_positive l |>.le
  start := ⟨fun c ↦ match c with
    | .inl _ => 1/1000
    | .inr (.inl _) => 1/50
    | .inr (.inr (.inl (_,b,_))) => ![1/10,1/5] b
    | .inr (.inr (.inr _)) => 1/5,
      ⟨fun _ ↦ by norm_num [mindActivity],fun _ _ ↦ by norm_num [mindTrace]⟩⟩
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun _ h ↦ input h
  measurable := by
    intro h _
    exact input_measurable.comp (actionPast_measurable.comp
      ((measurable_id.max measurable_const).prodMk measurable_const))
  nonnegative := fun _ _ _ _ i ↦ (show (0:ℝ) ≤ 1 by norm_num).trans (input_bounds _ i).1
  bounded := fun _ _ _ _ ↦ ⟨4,by norm_num,fun _ _ ↦ input_norm _⟩
  pause := (mind 1 (-3/100)).pause
  pause_pos := (admission (by norm_num : (0:ℝ)<1) (-3/100)).pause_positive
  reads := (mind 1 (-3/100)).reads

/-- Its finite restrictions are verified references with their own input and focus. -/
def reference (H : ℝ≥0) : LearningReference (mind 1 (-3/100)).drift H :=
  ResponsivePerturbation.reference referenceData rfl H

/-- The source's V guard is strictly positive for every physical state. -/
theorem guard_positive (t : ℝ) :
    0 < referenceData.reads.guards false (referenceData.realPath t) 0 := by
  change 0 < (mind 1 (-3/100)).reads.output
    (physicalReadState 0 (referenceData.realPath t))-((-3/100:ℚ):ℝ)
  norm_num only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat]
  exact sub_pos.mpr (output_eligible 1 _)

/-- Every native V event in a finite horizon is at its actual refractory release. -/
theorem acts (H : ℝ) (k : ℕ) (hk : (k:ℝ)/5 ≤ H) :
    (referenceData.native H false).release k = (k:ℝ)/5 ∧
    ((referenceData.native H false).search k).event = some ((k:ℝ)/5,0) := by
  have hρ : referenceData.pause false = (1/5:ℝ) := by
    norm_num [referenceData,mind,RationalMind.toInstance,data]
  have hr : (referenceData.native H false).release k = (k:ℝ)/5 := by
    induction k with
    | zero => simpa using (referenceData.native H false).initial_release
    | succ k ih =>
      have hk' : (k:ℝ)/5 ≤ H := by push_cast at hk; linarith
      have hrk := ih hk'
      obtain ⟨t,w,he,ht⟩ := native_qualified_by ((referenceData.native H false).search k)
        ⟨hrk.le,hk'⟩ 0 (guard_positive _).le
      have hat := ((referenceData.native H false).search k).attained t w he
      have htk : t = (k:ℝ)/5 := le_antisymm ht (hrk ▸ hat.1)
      subst t
      rw [(referenceData.native H false).next_release k _ w he,hρ]
      push_cast
      ring
  obtain ⟨t,w,he,ht⟩ := native_qualified_by ((referenceData.native H false).search k)
    ⟨hr.le,hk⟩ 0 (guard_positive _).le
  have hat := ((referenceData.native H false).search k).attained t w he
  have htk : t = (k:ℝ)/5 := le_antisymm ht (hr ▸ hat.1)
  have hw : w = 0 := Subsingleton.elim _ _
  subst t; subst w
  exact ⟨hr,he⟩

/-- Strict-past input on the interior of the kth action phase receives exactly
k+1 acts. Endpoint conventions do not change the integrated phase equation. -/
theorem received_count (H : ℝ) (k : ℕ) (t : ℝ)
    (ht : (k:ℝ)/5 < t) (ht' : t ≤ ((k+1:ℕ):ℝ)/5) (htH : t ≤ H) :
    nextIndex (actionPast t (nativeActionHistory (referenceData.native H false))) = k+1 := by
  let : DecidableEq (Fin 1) := fun a b ↦ Classical.propDecidable (a = b)
  let S := referenceData.native H false
  let h := actionPast t (nativeActionHistory S)
  apply (Nat.find_eq_iff _).mpr
  constructor
  · change (h.val (k+1)).2 = Sum.inr ()
    cases he : (S.search (k+1)).event with
    | none => simp [h,actionPast,nativeActionHistory,he,emptyActionSlot]
    | some p =>
      have hl := native_event_time_lower S (k+1) p.1 p.2 he
      have hρ : referenceData.pause false = (1/5:ℝ) := by
        norm_num [referenceData,mind,RationalMind.toInstance,data]
      rw [hρ] at hl
      have hnot : ¬ p.1 < t := by linarith
      simp [h,actionPast,nativeActionHistory,he,hnot,emptyActionSlot]
  · intro j hj
    change (h.val j).2 ≠ Sum.inr ()
    have hjk : j ≤ k := by omega
    have hjr : (j:ℝ)/5 < t := by
      have hh : (j:ℝ) ≤ k := by exact_mod_cast hjk
      linarith
    have he := (acts H j (hjr.le.trans htH)).2
    simp [h,actionPast,nativeActionHistory,S,he,hjr]

/-- The reference input is computed from its own native action record. -/
theorem input_phase (k : ℕ) (t : ℝ) (ht : (k:ℝ)/5 < t)
    (ht' : t ≤ ((k+1:ℕ):ℝ)/5) :
    referenceData.input t 0 = if Even (k+1) then 1 else 4 := by
  have ht0 : 0 ≤ t := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  let H : ℝ≥0 := t.toNNReal
  have hh : ((referenceData.toFinite H).coupledHistory false).val =
      nativeActionHistory (referenceData.native H false) := by
    apply Subtype.ext
    funext j
    rw [(physical_coupled_solution (referenceData.toFinite H)).2 false]
    change (nativeActionHistory
      ((referenceData.toFinite H).observe (referenceData.toFinite H).coupledPath false)).val j = _
    have he : ((referenceData.native H false).search j).event =
        (((referenceData.toFinite H).observe
          (referenceData.toFinite H).coupledPath false).search j).event :=
      physicalGlobal_native_event referenceData H false j
    simp only [nativeActionHistory,he]
  rw [physicalGlobal_input_eq referenceData H t ⟨ht0,Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht0]
  change input (actionPast t _) 0 = _
  rw [hh]
  unfold input
  rw [received_count H k t ht ht' (Real.le_coe_toNNReal t)]

end
end MindFormal.ResponsiveSearch.Settling

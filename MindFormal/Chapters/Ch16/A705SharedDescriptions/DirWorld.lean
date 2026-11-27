import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairWorld
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirSpec

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the native pair's experiment for any two admitted minds of the family. The world is
part 6's (training, blank, own bit from `11/2`, the partner's actual first act copied from `13/2`),
optionally with every input ended at `19/2`; the group starts both minds at the prepared state. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

/-- Two admitted minds of the family and whether every input ends at `19/2`. -/
structure PairFamily where
  D : Bool → RationalMind 3 2 Unit Unit (Fin 36)
  adm : ∀ a, (D a).Admissible
  sensed : ∀ a, (D a).sensed = Finset.univ
  endq : Bool

/-- The calendar of the family's world. -/
def famInput (endq : Bool) (t b : ℝ) (x : ActionSlot (Fin 3)) (i : Fin 3) : ℝ :=
  if endq = true ∧ 19 / 2 ≤ t then 0 else pairInput t b x i

theorem famInput_measurable (endq : Bool) (i : Fin 3) :
    Measurable fun z : ℝ × ℝ × ActionSlot (Fin 3) ↦ famInput endq z.1 z.2.1 z.2.2 i := by
  unfold famInput
  refine Measurable.ite ?_ measurable_const (pairInput_measurable i)
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const measurable_fst)

theorem famInput_cue (endq : Bool) (t b : ℝ) (x : ActionSlot (Fin 3)) (i : Fin 3) :
    famInput endq t b x i = famInput endq t (if 11 / 2 ≤ t then b else 0) x i := by
  unfold famInput
  rw [pairInput_cue t b x i]

theorem famInput_bounds (endq : Bool) {t b : ℝ} (hb : b = 0 ∨ b = 1) (x : ActionSlot (Fin 3))
    (i : Fin 3) : 0 ≤ famInput endq t b x i ∧ famInput endq t b x i ≤ 1 := by
  unfold famInput
  split_ifs
  · norm_num
  · exact pairInput_bounds hb x i

theorem famInput_early (endq : Bool) {t : ℝ} (ht : t < 19 / 2) (b : ℝ) (x : ActionSlot (Fin 3))
    (i : Fin 3) : famInput endq t b x i = pairInput t b x i := by
  unfold famInput
  split_ifs with h
  · exact absurd h.2 (not_le.mpr ht)
  · rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Mind `a` of the family at noise size `e`. -/
abbrev famMind (F : PairFamily) (a : Bool) (e : ℝ) : EquationInstance 3 2 Unit Unit (Fin 36) :=
  (F.D a).toInstance (F.adm a) e

/-- The family's world. -/
def famWorld (F : PairFamily) (X : PairSetup ℱ) :
    PrimitiveWorld μ ℱ (fun a : Bool ↦ (famMind F a X.e).sensed) where
  emit t h ω a i := famInput F.endq t (X.bit a ω) ((h (!a)).val 0) i
  joint := by
    apply Measurable.of_eval; intro a
    apply measurable_pi_iff.mpr; intro i
    have ht : Measurable fun p : ℝ≥0 × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦ (p.1 : ℝ) :=
      measurable_coe_nnreal_real.comp measurable_fst
    have hh : Measurable fun p : ℝ≥0 × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
        (p.2.1 (!a)).val := measurable_subtype_coe.comp ((measurable_pi_apply _).comp measurable_snd.fst)
    have hslot : Measurable fun p : ℝ≥0 × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
        (actionPast (p.1 : ℝ) (p.2.1 (!a)).val).val 0 :=
      (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (actionPast_measurable.comp (ht.prodMk hh)))
    have hb : Measurable fun p : ℝ≥0 × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦ X.bit a p.2.2 :=
      ((X.bit_known a).mono (ℱ.le _) le_rfl).comp measurable_snd.snd
    exact (famInput_measurable F.endq i).comp (ht.prodMk (hb.prodMk hslot))
  progressive := by
    intro T
    have hm : ∀ a, (11 / 2 : ℝ) ≤ (T : ℝ) → Measurable[ℱ T] (X.bit a) := by
      intro a hT
      have hT' : (11 / 2 : ℝ≥0) ≤ T := by
        rw [← NNReal.coe_le_coe]; simpa using hT
      exact (X.bit_known a).mono (ℱ.mono hT') le_rfl
    generalize X.bit = f at hm ⊢
    let : MeasurableSpace Ω := ℱ T
    apply Measurable.of_eval; intro a
    apply measurable_pi_iff.mpr; intro i
    have ht : Measurable fun p : Iic T × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
        ((p.1 : ℝ≥0) : ℝ) := measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
    have hh : Measurable fun p : Iic T × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
        (p.2.1 (!a)).val := measurable_subtype_coe.comp ((measurable_pi_apply _).comp measurable_snd.fst)
    have hslot : Measurable fun p : Iic T × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
        (actionPast ((p.1 : ℝ≥0) : ℝ) (p.2.1 (!a)).val).val 0 :=
      (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (actionPast_measurable.comp (ht.prodMk hh)))
    have hb : Measurable fun p : Iic T × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
        (if (11 / 2 : ℝ) ≤ ((p.1 : ℝ≥0) : ℝ) then f a p.2.2 else 0) := by
      by_cases hT : (11 / 2 : ℝ) ≤ (T : ℝ)
      · exact Measurable.ite (measurableSet_le measurable_const ht) ((hm a hT).comp measurable_snd.snd)
          measurable_const
      · have hz : (fun p : Iic T × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
            (if (11 / 2 : ℝ) ≤ ((p.1 : ℝ≥0) : ℝ) then f a p.2.2 else 0)) = fun _ ↦ 0 := by
          funext p
          split_ifs with h
          · exact absurd (h.trans (by exact_mod_cast p.1.2)) hT
          · rfl
        rw [hz]; exact measurable_const
    have heq : (fun p : Iic T × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
        famInput F.endq ((p.1 : ℝ≥0) : ℝ) (f a p.2.2) ((actionPast ((p.1 : ℝ≥0) : ℝ) (p.2.1 (!a)).val).val 0) i) =
        fun p ↦ famInput F.endq ((p.1 : ℝ≥0) : ℝ) (if (11 / 2 : ℝ) ≤ ((p.1 : ℝ≥0) : ℝ) then f a p.2.2 else 0)
          ((actionPast ((p.1 : ℝ≥0) : ℝ) (p.2.1 (!a)).val).val 0) i := by
      funext p; exact famInput_cue _ _ _ _ _
    change Measurable fun p : Iic T × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
        famInput F.endq ((p.1 : ℝ≥0) : ℝ) (f a p.2.2) ((actionPast ((p.1 : ℝ≥0) : ℝ) (p.2.1 (!a)).val).val 0) i
    rw [heq]
    exact (famInput_measurable F.endq i).comp (ht.prodMk (hb.prodMk hslot))
  common_bound := .of_forall fun ω h _ ↦ ⟨1, zero_le_one, fun t _ ↦ by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    have hb := famInput_bounds F.endq (t := t) (X.bit_binary a ω) ((actionPast t (h (!a)).val).val 0) i
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2⟩
  nonnegative t h ω a i :=
    (famInput_bounds F.endq (t := t) (X.bit_binary a ω) ((actionPast t (h (!a)).val).val 0) i).1
  off_sensed _ _ _ a i hi := by
    exfalso; apply hi
    change i ∈ (F.D a).sensed
    rw [F.sensed a]; exact Finset.mem_univ i

/-- The family's primitive group. -/
def famGroup (F : PairFamily) (X : PairSetup ℱ) :
    PrimitiveGroup μ ℱ Bool (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) (Fin 36) where
  member a := famMind F a X.e
  admission a := hsAdmissionOfConstant ((F.D a).admission (F.adm a) X.e_pos) ⟨_, fun _ ↦ rfl⟩
  start _ _ := pairStart
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ pairStart_physical
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := famWorld F X

variable [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- The family's native continuation. -/
def famContinuation (F : PairFamily) (X : PairSetup ℱ) :
    PrimitiveGroup.NativeContinuation (famGroup (μ := μ) F X) hB :=
  Classical.choice ((famGroup F X).exists_native_continuation hB hnull)

def famRegulator (F : PairFamily) (X : PairSetup ℱ) : (famContinuation hB hnull F X).Regulator :=
  Classical.choice ((famContinuation hB hnull F X).exists_regulator hnull)

theorem fam_input_le (F : PairFamily) (X : PairSetup ℱ) (t : ℝ≥0) (ω : Ω) (a : Bool) :
    ‖(famContinuation hB hnull F X).rawInput t ω a‖ ≤ ((1 : ℕ) : ℝ≥0) := by
  rw [(famContinuation hB hnull F X).rawInput_horizon (le_refl t) ω]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  have hb := famInput_bounds F.endq (t := t) (X.bit_binary a ω)
    ((actionPast t ((famContinuation hB hnull F X).records t ω (!a) false).val).val 0) i
  change ‖famInput F.endq t (X.bit a ω) _ i‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  simpa using hb.2

/-- The family's complete native experiment. -/
def famExperiment (F : PairFamily) (X : PairSetup ℱ) :
    CompleteExperiment (A := Bool) (N := fun _ ↦ 3) (n := fun _ ↦ 2) (V := fun _ ↦ Unit)
      (Λ := fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete (famRegulator hB hnull F X) (fun _ ↦ ⌈‖pairStart‖⌉₊) 1
    (fun _ _ ↦ rfl) (fam_input_le hB hnull F X)

theorem fam_member (F : PairFamily) (X : PairSetup ℱ) (a : Bool) :
    (famExperiment hB hnull F X).observed.member a = famMind F a X.e := rfl

theorem fam_release (F : PairFamily) (X : PairSetup ℱ) (a : Bool) (ω : Ω) (c : Bool) :
    (famExperiment hB hnull F X).observed.release a ω c = 0 := rfl

theorem fam_floor (F : PairFamily) (X : PairSetup ℱ) (a : Bool) :
    CountableContinuationRepair.OrdinaryFloor (famExperiment hB hnull F X) a := by
  refine ⟨fun _ ↦ rfl, ?_, fun _ ↦ rfl⟩
  intro c hc
  change (if mindFloor c then some 0 else none) = none
  rw [hc]
  rfl

theorem fam_floorOnly (F : PairFamily) (X : PairSetup ℱ) :
    A674GeneralNoise.FloorOnly (famExperiment hB hnull F X) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem fam_initial (F : PairFamily) (X : PairSetup ℱ) :
    ∀ᵐ ω ∂μ, ∀ a, (famExperiment hB hnull F X).observed.path a 0 ω = pairStart :=
  (famContinuation hB hnull F X).initial

/-- The received input at time `t` is the calendar read from the partner's actual records at any
horizon `H ≥ t`. -/
theorem fam_input_eq (F : PairFamily) (X : PairSetup ℱ) {t H : ℝ≥0} (ht : t ≤ H) (ω : Ω) (a : Bool)
    (i : Fin 3) :
    (famExperiment hB hnull F X).observed.input t ω a i = famInput F.endq t (X.bit a ω)
      ((actionPast t ((famExperiment hB hnull F X).observed.records H ω (!a) false).val).val 0) i := by
  change (famContinuation hB hnull F X).rawInput t ω a i = _
  rw [(famContinuation hB hnull F X).rawInput_horizon ht ω]
  rfl

end
end MindFormal.A705SharedDescriptions

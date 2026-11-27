import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairRun
import MindFormal.Run.A678NativeEncounter.Prepared
import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.CountableContinuationRepair.SharpNative

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29 part 6: the stream of the acquired two-bit pair on the original ground. The world
gives both minds training `1/40` on every content before `4`, then nothing, then from `11/2`
each mind's own private bit on its content `0` (`P` to the first mind, `Q` to the second),
and from `13/2` the partner's actual first recorded act, if it was made by `25/4`, copied as
`1/20` through a fixed wiring (the partner's content `0` arrives on content `1`, its content
`1` on content `0`); a missing act sends nothing and a wrong act is copied wrong. The world
reads only strictly earlier acts and never a private state; the bits are any binary
variables known by `11/2`. The group starts both minds with no links, no values and
activities and traces at the training fixed point, and releases both clocks at zero. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

/-- The fixed wiring of returned acts. -/
def pairSwap (i : Fin 3) : Fin 3 := if i.val = 0 then 1 else if i.val = 1 then 0 else 2

/-- The returned input on content `i` at time `t`, read from the partner's first slot. -/
def pairReturn (t : ℝ) (x : ActionSlot (Fin 3)) (i : Fin 3) : ℝ :=
  if 13 / 2 ≤ t ∧ x.1 ≤ 25 / 4 ∧ x.2 = Sum.inl (pairSwap i) then 1 / 20 else 0

/-- The calendar's input on content `i` at time `t` for own bit `b` and partner slot `x`. -/
def pairInput (t b : ℝ) (x : ActionSlot (Fin 3)) (i : Fin 3) : ℝ :=
  (if t < 4 then 1 / 40 else 0) + (if 11 / 2 ≤ t ∧ i.val = 0 then b / 20 else 0) +
    pairReturn t x i

theorem pairInput_measurable (i : Fin 3) :
    Measurable fun z : ℝ × ℝ × ActionSlot (Fin 3) ↦ pairInput z.1 z.2.1 z.2.2 i := by
  unfold pairInput pairReturn
  refine ((Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
    measurable_const).add (Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      (MeasurableSet.const _)) (measurable_snd.fst.div_const _) measurable_const)).add ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_snd.snd.fst measurable_const).inter
      (measurable_snd.snd.snd (measurableSet_singleton _)))

theorem pairInput_cue (t b : ℝ) (x : ActionSlot (Fin 3)) (i : Fin 3) :
    pairInput t b x i = pairInput t (if 11 / 2 ≤ t then b else 0) x i := by
  unfold pairInput
  by_cases h : 11 / 2 ≤ t
  · simp only [h, ite_true]
  · simp only [h, ite_false, false_and]

/-- The pair's bits and noise size: any two binary variables known by `11/2`. -/
structure PairSetup {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) where
  e : ℝ
  e_pos : 0 < e
  P : Ω → ℝ
  Q : Ω → ℝ
  P_known : Measurable[ℱ (11 / 2)] P
  Q_known : Measurable[ℱ (11 / 2)] Q
  P_binary : ∀ ω, P ω = 0 ∨ P ω = 1
  Q_binary : ∀ ω, Q ω = 0 ∨ Q ω = 1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

namespace PairSetup
variable (X : PairSetup ℱ)

/-- Mind `a`'s own bit. -/
def bit (a : Bool) (ω : Ω) : ℝ := if a then X.Q ω else X.P ω

theorem bit_known (a : Bool) : Measurable[ℱ (11 / 2)] (X.bit a) := by
  cases a
  · exact X.P_known
  · exact X.Q_known

theorem bit_binary (a : Bool) (ω : Ω) : X.bit a ω = 0 ∨ X.bit a ω = 1 := by
  cases a
  · exact X.P_binary ω
  · exact X.Q_binary ω

end PairSetup

theorem pairInput_bounds {t b : ℝ} (hb : b = 0 ∨ b = 1) (x : ActionSlot (Fin 3)) (i : Fin 3) :
    0 ≤ pairInput t b x i ∧ pairInput t b x i ≤ 1 := by
  unfold pairInput pairReturn
  rcases hb with rfl | rfl <;> split_ifs <;> norm_num

/-- The pair's world. -/
def pairWorld (X : PairSetup ℱ) : PrimitiveWorld μ ℱ (fun a : Bool ↦ (pairMind a X.e).sensed) where
  emit t h ω a i := pairInput t (X.bit a ω) ((h (!a)).val 0) i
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
    exact (pairInput_measurable i).comp (ht.prodMk (hb.prodMk hslot))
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
        pairInput ((p.1 : ℝ≥0) : ℝ) (f a p.2.2) ((actionPast ((p.1 : ℝ≥0) : ℝ) (p.2.1 (!a)).val).val 0) i) =
        fun p ↦ pairInput ((p.1 : ℝ≥0) : ℝ) (if (11 / 2 : ℝ) ≤ ((p.1 : ℝ≥0) : ℝ) then f a p.2.2 else 0)
          ((actionPast ((p.1 : ℝ≥0) : ℝ) (p.2.1 (!a)).val).val 0) i := by
      funext p; exact pairInput_cue _ _ _ _
    change Measurable fun p : Iic T × (ActionHistories Bool (fun _ ↦ 3) × Ω) ↦
        pairInput ((p.1 : ℝ≥0) : ℝ) (f a p.2.2) ((actionPast ((p.1 : ℝ≥0) : ℝ) (p.2.1 (!a)).val).val 0) i
    rw [heq]
    exact (pairInput_measurable i).comp (ht.prodMk (hb.prodMk hslot))
  common_bound := .of_forall fun ω h _ ↦ ⟨1, zero_le_one, fun t _ ↦ by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    have hb := pairInput_bounds (t := t) (X.bit_binary a ω) ((actionPast t (h (!a)).val).val 0) i
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2⟩
  nonnegative t h ω a i :=
    (pairInput_bounds (t := t) (X.bit_binary a ω) ((actionPast t (h (!a)).val).val 0) i).1
  off_sensed _ _ _ _ i hi := absurd (Finset.mem_univ i) hi

/-- The pair's entering state: no links and no values, activities and traces at the training
fixed point. -/
def pairStart : MindState (Fin 3) 2 Unit Unit := fun c ↦
  match c with
  | .inl _ => 0
  | .inr (.inl _) => (PairChain.xStart : ℝ)
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => (PairChain.xStart : ℝ)

theorem xStart_pos : (0 : ℝ) < (PairChain.xStart : ℝ) := by norm_num [PairChain.xStart]

theorem pairStart_physical : PhysicalMindState pairStart :=
  ⟨fun _ ↦ xStart_pos.le, fun _ _ ↦ xStart_pos.le⟩

/-- The pair's primitive group. -/
def pairGroup (X : PairSetup ℱ) :
    PrimitiveGroup μ ℱ Bool (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) (Fin 36) where
  member a := pairMind a X.e
  admission a := hsAdmissionOfConstant ((pairData a).admission (pairData_admissible a) X.e_pos)
    ⟨_, fun _ ↦ rfl⟩
  start _ _ := pairStart
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ pairStart_physical
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := pairWorld X

variable [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- The pair's actual native continuation. -/
def pairContinuation (X : PairSetup ℱ) :
    PrimitiveGroup.NativeContinuation (pairGroup (μ := μ) X) hB :=
  Classical.choice ((pairGroup X).exists_native_continuation hB hnull)

def pairRegulator (X : PairSetup ℱ) : (pairContinuation hB hnull X).Regulator :=
  Classical.choice ((pairContinuation hB hnull X).exists_regulator hnull)

theorem pair_input_le (X : PairSetup ℱ) (t : ℝ≥0) (ω : Ω) (a : Bool) :
    ‖(pairContinuation hB hnull X).rawInput t ω a‖ ≤ ((1 : ℕ) : ℝ≥0) := by
  rw [(pairContinuation hB hnull X).rawInput_horizon (le_refl t) ω]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  have hb := pairInput_bounds (t := t) (X.bit_binary a ω)
    ((actionPast t ((pairContinuation hB hnull X).records t ω (!a) false).val).val 0) i
  change ‖pairInput t (X.bit a ω) _ i‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  simpa using hb.2

/-- The pair's complete native experiment. -/
def pairExperiment (X : PairSetup ℱ) :
    CompleteExperiment (A := Bool) (N := fun _ ↦ 3) (n := fun _ ↦ 2) (V := fun _ ↦ Unit)
      (Λ := fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete (pairRegulator hB hnull X) (fun _ ↦ ⌈‖pairStart‖⌉₊) 1
    (fun _ _ ↦ rfl) (pair_input_le hB hnull X)

theorem pair_member (X : PairSetup ℱ) (a : Bool) :
    (pairExperiment hB hnull X).observed.member a = pairMind a X.e := rfl

theorem pair_release (X : PairSetup ℱ) (a : Bool) (ω : Ω) (c : Bool) :
    (pairExperiment hB hnull X).observed.release a ω c = 0 := rfl

theorem pair_floor (X : PairSetup ℱ) (a : Bool) :
    CountableContinuationRepair.OrdinaryFloor (pairExperiment hB hnull X) a := by
  refine ⟨fun _ ↦ rfl, ?_, fun _ ↦ rfl⟩
  intro c hc
  change (if mindFloor c then some 0 else none) = none
  rw [hc]
  rfl

theorem pair_floorOnly (X : PairSetup ℱ) : A674GeneralNoise.FloorOnly (pairExperiment hB hnull X) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem pair_initial (X : PairSetup ℱ) :
    ∀ᵐ ω ∂μ, ∀ a, (pairExperiment hB hnull X).observed.path a 0 ω = pairStart :=
  (pairContinuation hB hnull X).initial

/-- The received input at time `t` is the calendar read from the partner's actual records at
any horizon `H ≥ t`. -/
theorem pair_input_eq (X : PairSetup ℱ) {t H : ℝ≥0} (ht : t ≤ H) (ω : Ω) (a : Bool) (i : Fin 3) :
    (pairExperiment hB hnull X).observed.input t ω a i = pairInput t (X.bit a ω)
      ((actionPast t ((pairExperiment hB hnull X).observed.records H ω (!a) false).val).val 0) i := by
  change (pairContinuation hB hnull X).rawInput t ω a i = _
  rw [(pairContinuation hB hnull X).rawInput_horizon ht ω]
  rfl

end
end MindFormal.A705SharedDescriptions

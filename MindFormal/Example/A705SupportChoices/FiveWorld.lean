import MindFormal.Example.A705SupportChoices.FiveMind
import MindFormal.Tools.A705SupportChoices.Retained
import MindFormal.Run.A678NativeEncounter.Prepared
import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.CountableContinuationRepair.SharpNative
import MindFormal.Run.GroupsWorld.GroupGlobal
import MindFormal.Run.GroupsWorld.NativeRegulator

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.16 §3: the retained-last-free-act calendar of the five-mind example on the original
ground. Two cycles of 450: in each, four exposures of 110 (old, new, old, new): the requested
act's content receives `1` for 100; from 2 after the exposure starts the world returns, on the
primary port, `1/10⁴` times the payoff of the mind's own actual act (its slot `5c+e`) against
the retained commitments (`Σ_{j≠i} 1[a_i = a_j]`, the table with `γ = 1, c = 0`); the free
window `[440, 445)` offers `1` to both act contents. The retained commitments of the first
cycle are the prepared last free commitments `S₀`; those of the second are each partner's
actual free commitment (its slot `4`), or its prepared one if it made none. The world reads
only actual strictly earlier acts. The group starts each mind with no links, activity or
traces and compared values `(old, new) = (4, 0)` unseeded, `(0, 4)` seeded. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

/-- A slot's label as a commitment: old `false`, new `true`. -/
def commitOf (z : Fin 3 ⊕ Unit) : Option Bool :=
  match z with
  | .inl c => if c.val = 0 then some false else if c.val = 1 then some true else none
  | .inr _ => none

/-- The payoff of act `L` for mind `a` against retained commitments `R`. -/
def payoffOf (R : Fin 5 → Bool) (a : Fin 5) (L : Bool) : ℝ :=
  coordinationPayoff (fun _ _ ↦ 1) (fun _ ↦ 0) (Function.update R a L) a

/-- The retained commitments of cycle `c`. -/
def retainedOf (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (c : ℕ) (j : Fin 5) : Bool :=
  if c = 0 then S0 j else (commitOf (lab j 4)).getD (S0 j)

/-- The returned payoff of exposure `e` of cycle `c`. -/
def payoffInput (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c e : ℕ) : ℝ :=
  match commitOf (lab a (5 * c + e)) with
  | some L => payoffOf (retainedOf S0 lab c) a L / 10 ^ 4
  | none => 0

/-- The requested act of exposure `e`. -/
def exAct (e : ℕ) : Fin 3 := if e % 2 = 0 then 0 else 1

/-- One exposure, `w` after it starts. -/
def expo (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c e : ℕ) (w : ℝ) (i : Fin 3) : ℝ :=
  if w < 100 then
    (if i = exAct e then 1 else 0) + (if 2 ≤ w ∧ i = 2 then payoffInput S0 lab a c e else 0)
  else 0

/-- One cycle, `τ` after it starts. -/
def cycleInput (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c : ℕ) (τ : ℝ) (i : Fin 3) : ℝ :=
  if τ < 110 then expo S0 lab a c 0 τ i
  else if τ < 220 then expo S0 lab a c 1 (τ - 110) i
  else if τ < 330 then expo S0 lab a c 2 (τ - 220) i
  else if τ < 440 then expo S0 lab a c 3 (τ - 330) i
  else if τ < 445 then (if i.val < 2 then 1 else 0) else 0

/-- The calendar's input. -/
def fiveInput (S0 : Fin 5 → Bool) (t : ℝ) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (i : Fin 3) : ℝ :=
  if t < 450 then cycleInput S0 lab a 0 t i
  else if t < 900 then cycleInput S0 lab a 1 (t - 450) i else 0

theorem payoffOf_bounds (R : Fin 5 → Bool) (a : Fin 5) (L : Bool) : 0 ≤ payoffOf R a L ∧ payoffOf R a L ≤ 4 := by
  unfold payoffOf coordinationPayoff
  simp only [Function.update_self, ite_self, sub_zero]
  constructor
  · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  · calc ∑ j ∈ Finset.univ.erase a, (if L = Function.update R a L j then (1 : ℝ) else 0)
          ≤ ∑ _j ∈ Finset.univ.erase a, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      _ = 4 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a)]; simp

theorem payoffInput_bounds (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c e : ℕ) :
    0 ≤ payoffInput S0 lab a c e ∧ payoffInput S0 lab a c e ≤ 4 / 10 ^ 4 := by
  unfold payoffInput
  split
  · have := payoffOf_bounds (retainedOf S0 lab c) a ‹_›
    constructor
    · exact div_nonneg this.1 (by norm_num)
    · exact div_le_div_of_nonneg_right this.2 (by norm_num)
  · norm_num

theorem expo_bounds (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c e : ℕ) (w : ℝ) (i : Fin 3) :
    0 ≤ expo S0 lab a c e w i ∧ expo S0 lab a c e w i ≤ 1 := by
  have hp := payoffInput_bounds S0 lab a c e
  have he : exAct e ≠ 2 := by unfold exAct; split_ifs <;> decide
  unfold expo
  split_ifs with h1 h2 h3 h3
  · exact absurd (h2.symm.trans h3.2) he
  · norm_num
  · constructor <;> linarith [hp.1, hp.2]
  · norm_num
  · norm_num

theorem cycleInput_bounds (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c : ℕ) (τ : ℝ) (i : Fin 3) :
    0 ≤ cycleInput S0 lab a c τ i ∧ cycleInput S0 lab a c τ i ≤ 1 := by
  unfold cycleInput
  split_ifs <;> first | exact expo_bounds _ _ _ _ _ _ _ | norm_num

theorem fiveInput_bounds (S0 : Fin 5 → Bool) (t : ℝ) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (i : Fin 3) :
    0 ≤ fiveInput S0 t lab a i ∧ fiveInput S0 t lab a i ≤ 1 := by
  unfold fiveInput
  split_ifs <;> first | exact cycleInput_bounds _ _ _ _ _ _ | norm_num

theorem expo_measurable (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c e : ℕ) (d : ℝ) (i : Fin 3) :
    Measurable fun τ : ℝ ↦ expo S0 lab a c e (τ - d) i := by
  unfold expo
  refine Measurable.ite (measurableSet_lt (measurable_id.sub_const d) measurable_const) ?_ measurable_const
  refine measurable_const.add (Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_le measurable_const (measurable_id.sub_const d)).inter (MeasurableSet.const _)

theorem cycleInput_measurable (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c : ℕ) (d : ℝ) (i : Fin 3) :
    Measurable fun τ : ℝ ↦ cycleInput S0 lab a c (τ - d) i := by
  unfold cycleInput
  have hs (k : ℝ) : MeasurableSet {τ : ℝ | τ - d < k} := measurableSet_lt (measurable_id.sub_const d) measurable_const
  have h0 := expo_measurable S0 lab a c 0 d i
  have h1 : Measurable fun τ : ℝ ↦ expo S0 lab a c 1 (τ - d - 110) i := by
    simpa [sub_sub] using expo_measurable S0 lab a c 1 (d + 110) i
  have h2 : Measurable fun τ : ℝ ↦ expo S0 lab a c 2 (τ - d - 220) i := by
    simpa [sub_sub] using expo_measurable S0 lab a c 2 (d + 220) i
  have h3 : Measurable fun τ : ℝ ↦ expo S0 lab a c 3 (τ - d - 330) i := by
    simpa [sub_sub] using expo_measurable S0 lab a c 3 (d + 330) i
  exact Measurable.ite (hs 110) h0 (Measurable.ite (hs 220) h1 (Measurable.ite (hs 330) h2
    (Measurable.ite (hs 440) h3 (Measurable.ite (hs 445) measurable_const measurable_const))))

theorem fiveInput_measurable_t (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (i : Fin 3) :
    Measurable fun t : ℝ ↦ fiveInput S0 t lab a i := by
  unfold fiveInput
  have h0 : Measurable fun t : ℝ ↦ cycleInput S0 lab a 0 t i := by
    simpa using cycleInput_measurable S0 lab a 0 0 i
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) h0
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (cycleInput_measurable S0 lab a 1 450 i) measurable_const)

/-- The calendar reads only the first ten slots of each mind. -/
def labTen (lab : Fin 5 → Fin 10 → Fin 3 ⊕ Unit) (b : Fin 5) (k : ℕ) : Fin 3 ⊕ Unit :=
  if h : k < 10 then lab b ⟨k, h⟩ else Sum.inr ()

theorem fiveInput_ten (S0 : Fin 5 → Bool) (t : ℝ) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (i : Fin 3) :
    fiveInput S0 t lab a i = fiveInput S0 t (labTen fun b k ↦ lab b k.val) a i := by
  have hp (c e : ℕ) (hce : 5 * c + e < 10) : payoffInput S0 lab a c e =
      payoffInput S0 (labTen fun b k ↦ lab b k.val) a c e := by
    unfold payoffInput retainedOf labTen
    simp [hce]
  unfold fiveInput cycleInput expo
  rw [hp 0 0 (by norm_num), hp 0 1 (by norm_num), hp 0 2 (by norm_num), hp 0 3 (by norm_num),
    hp 1 0 (by norm_num), hp 1 1 (by norm_num), hp 1 2 (by norm_num), hp 1 3 (by norm_num)]

theorem fiveInput_measurable (S0 : Fin 5 → Bool) (a : Fin 5) (i : Fin 3) :
    Measurable fun p : ℝ × (Fin 5 → Fin 10 → Fin 3 ⊕ Unit) ↦ fiveInput S0 p.1 (labTen p.2) a i :=
  measurable_from_prod_countable_left fun L ↦ fiveInput_measurable_t S0 (labTen L) a i

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The world reads strictly earlier slot labels. -/
def slotLabels (h : (a : Fin 5) → FiniteActionHistory (Fin 3)) : Fin 5 → Fin 10 → Fin 3 ⊕ Unit :=
  fun b k ↦ ((h b).val k.val).2

theorem slotLabels_measurable {X : Type*} [MeasurableSpace X] {τ : X → ℝ}
    {h : X → ActionHistories (Fin 5) (fun _ ↦ 3)} (hτ : Measurable τ) (hh : Measurable h) :
    Measurable fun x ↦ slotLabels (fun a ↦ actionPast (τ x) (h x a).val) := by
  apply measurable_pi_iff.mpr; intro b
  apply measurable_pi_iff.mpr; intro k
  have hb : Measurable fun x ↦ (h x b).val := measurable_subtype_coe.comp ((measurable_pi_apply _).comp hh)
  exact measurable_snd.comp ((measurable_pi_apply k.val).comp
    (measurable_subtype_coe.comp (actionPast_measurable.comp (hτ.prodMk hb))))

/-- The world's emission, through the slot labels it reads. -/
theorem emit_eq (S0 : Fin 5 → Bool) (t : ℝ) (h : (a : Fin 5) → FiniteActionHistory (Fin 3)) (a : Fin 5) (i : Fin 3) :
    fiveInput S0 t (fun b k ↦ ((h b).val k).2) a i = fiveInput S0 t (labTen (slotLabels h)) a i :=
  fiveInput_ten S0 t _ a i

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- The five-mind world. -/
def fiveWorld (S0 : Fin 5 → Bool) (e : ℝ) :
    PrimitiveWorld μ ℱ (fun a : Fin 5 ↦ (fiveMind a e).sensed) where
  emit t h _ a i := fiveInput S0 t (fun b k ↦ ((h b).val k).2) a i
  joint := by
    apply measurable_pi_iff.mpr; intro a
    apply measurable_pi_iff.mpr; intro i
    have hm := (fiveInput_measurable S0 a i).comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (slotLabels_measurable (X := ℝ≥0 × (ActionHistories (Fin 5) (fun _ ↦ 3) × Ω))
          (measurable_coe_nnreal_real.comp measurable_fst) measurable_snd.fst))
    convert hm using 1
    funext p
    exact emit_eq S0 _ _ a i
  progressive := by
    intro T
    let : MeasurableSpace Ω := ℱ T
    apply Measurable.of_eval; intro a
    apply measurable_pi_iff.mpr; intro i
    have ht : Measurable fun p : Iic T × (ActionHistories (Fin 5) (fun _ ↦ 3) × Ω) ↦ ((p.1 : ℝ≥0) : ℝ) :=
      measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
    have hm := (fiveInput_measurable S0 a i).comp
      (ht.prodMk (slotLabels_measurable ht measurable_snd.fst))
    convert hm using 1
    funext p
    exact emit_eq S0 _ _ a i
  common_bound := .of_forall fun _ _ _ ↦ ⟨1, zero_le_one, fun t _ ↦ by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (fiveInput_bounds _ _ _ a i).1]
    exact (fiveInput_bounds _ _ _ a i).2⟩
  nonnegative _ _ _ a i := (fiveInput_bounds _ _ _ a i).1
  off_sensed _ _ _ _ i hi := absurd (Finset.mem_univ i) hi

/-- The entering state: no links, activity or traces; compared values `(4,0)` unseeded,
`(0,4)` seeded; every other value zero. -/
def fiveStart (seed : Bool) : MindState (Fin 3) 2 Unit Unit := fun c ↦
  match c with
  | .inr (.inr (.inl (i, b, _))) =>
      if b.val = 0 then (if i.val = 0 then (if seed then 0 else 4) else if i.val = 1 then (if seed then 4 else 0) else 0)
      else 0
  | _ => 0

theorem fiveStart_physical (seed : Bool) : PhysicalMindState (fiveStart seed) :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- The prepared five-mind setup: the prepared last free commitments and the noise size. -/
structure FiveSetup where
  S0 : Fin 5 → Bool
  e : ℝ
  e_pos : 0 < e

/-- The five-mind primitive group. -/
def fiveGroup (X : FiveSetup) :
    PrimitiveGroup μ ℱ (Fin 5) (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) (Fin 90) where
  member a := fiveMind a X.e
  admission a := hsAdmissionOfConstant (fiveMind_admission a X.e_pos) ⟨_, fun _ ↦ rfl⟩
  start a _ := fiveStart (X.S0 a)
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ fiveStart_physical _
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := fiveWorld X.S0 X.e

variable [ℱ.IsRightContinuous] {B : Fin 90 → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- The group's actual native continuation. -/
def fiveContinuation (X : FiveSetup) : PrimitiveGroup.NativeContinuation (fiveGroup (μ := μ) (ℱ := ℱ) X) hB :=
  Classical.choice ((fiveGroup X).exists_native_continuation hB hnull)

def fiveRegulator (X : FiveSetup) : (fiveContinuation hB hnull X).Regulator :=
  Classical.choice ((fiveContinuation hB hnull X).exists_regulator hnull)

theorem five_input_le (X : FiveSetup) (t : ℝ≥0) (ω : Ω) (a : Fin 5) :
    ‖(fiveContinuation hB hnull X).rawInput t ω a‖ ≤ ((1 : ℕ) : ℝ≥0) := by
  rw [(fiveContinuation hB hnull X).rawInput_horizon (le_refl t) ω]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  change ‖fiveInput X.S0 t _ a i‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (fiveInput_bounds _ _ _ a i).1]
  simpa using (fiveInput_bounds _ _ _ a i).2

/-- The five-mind complete native experiment. -/
def fiveExperiment (X : FiveSetup) :
    CompleteExperiment (A := Fin 5) (N := fun _ ↦ 3) (n := fun _ ↦ 2) (V := fun _ ↦ Unit)
      (Λ := fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete (fiveRegulator hB hnull X)
    (fun a ↦ ⌈‖fiveStart (X.S0 a)‖⌉₊) 1 (fun _ _ ↦ rfl) (five_input_le hB hnull X)

theorem five_member (X : FiveSetup) (a : Fin 5) :
    (fiveExperiment hB hnull X).observed.member a = fiveMind a X.e := rfl

theorem five_release (X : FiveSetup) (a : Fin 5) (ω : Ω) (c : Bool) :
    (fiveExperiment hB hnull X).observed.release a ω c = 0 := rfl

theorem five_floor (X : FiveSetup) (a : Fin 5) :
    CountableContinuationRepair.OrdinaryFloor (fiveExperiment hB hnull X) a := by
  refine ⟨fun _ ↦ rfl, ?_, fun _ ↦ rfl⟩
  intro c hc
  change (if mindFloor c then some 0 else none) = none
  rw [hc]
  rfl

theorem five_floorOnly (X : FiveSetup) : A674GeneralNoise.FloorOnly (fiveExperiment hB hnull X) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem five_initial (X : FiveSetup) :
    ∀ᵐ ω ∂μ, ∀ a, (fiveExperiment hB hnull X).observed.path a 0 ω = fiveStart (X.S0 a) :=
  (fiveContinuation hB hnull X).initial

/-- The received input at time `t` is the calendar read from all minds' actual records at any
horizon `H ≥ t`. -/
theorem five_input_eq (X : FiveSetup) {t H : ℝ≥0} (ht : t ≤ H) (ω : Ω) (a : Fin 5) (i : Fin 3) :
    (fiveExperiment hB hnull X).observed.input t ω a i = fiveInput X.S0 t
      (fun b k ↦ ((actionPast t ((fiveExperiment hB hnull X).observed.records H ω b false).val).val k).2) a i := by
  change (fiveContinuation hB hnull X).rawInput t ω a i = _
  rw [(fiveContinuation hB hnull X).rawInput_horizon ht ω]
  rfl

end
end MindFormal.A705SupportChoices

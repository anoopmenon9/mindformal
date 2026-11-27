/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Law
import MindFormal.Tools.A1052FamilyWitness.PreparedGround
import MindFormal.Run.A897NativeProbability.LocalComplete
import MindFormal.Run.A897NativeProbability.AllHorizon
import MindFormal.Run.A699Shared.FiniteAdmission
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option maxSynthPendingDepth 8

/-! **One ground for every command** (P3-61 C.2: "the sample includes that preparation and the
original finite Brownian vector, with their one common distribution"). On the usual augmentation of
the product of the preparation law and the independent Wiener measures, every command in `[0, 1]`
has a complete native run of an admitted member, all from the one preparation coordinate. Their
first-action probabilities have the finite Baire bounds, and by the uniqueness of the record law
every native realization of the learner at a command has those probabilities. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld A914PrimitiveLaw A1017BlankCoding
open A1052FamilyWitness.Prepared (GroundSpace groundMeasure groundFiltration groundSource
  groundBrownian measurable_prep map_prep)
open scoped NNReal ENNReal

variable {N n p q m : ℕ}

/-! ### The ground -/

section Ground
variable (m) (prep : Measure (St N n p q)) [IsProbabilityMeasure prep]

/-- The completed ground of the preparation and `m` Wiener sources. -/
abbrev cΩ := NullMeasurableSpace (GroundSpace (St N n p q) (Fin m))
  (groundMeasure (I := Fin m) prep)

/-- Its law. -/
def cμ : Measure (cΩ m prep) := (groundMeasure (I := Fin m) prep).completion

instance : IsProbabilityMeasure (cμ m prep) := by unfold cμ; infer_instance

/-- Its filtration: the usual augmentation. -/
def cF : Filtration ℝ≥0 (inferInstance : MeasurableSpace (cΩ m prep)) :=
  augFiltration (groundMeasure (I := Fin m) prep) (groundFiltration (St N n p q) (Fin m))

instance : (cF m prep).IsRightContinuous := by unfold cF; infer_instance

/-- Its sources. -/
def cB : Fin m → ℝ≥0 → cΩ m prep → ℝ := fun j t ω ↦ groundSource j t (ofCompl _ ω)

theorem cHB : BrownianFiltration (cμ m prep) (cF m prep) (cB m prep) :=
  aug_brownian (groundBrownian prep)

theorem cNull : ∀ s : Set (cΩ m prep), cμ m prep s = 0 → MeasurableSet[cF m prep 0] s := aug_null

/-- The preparation coordinate. -/
def cStart (ω : cΩ m prep) : St N n p q := (ofCompl _ ω).1

theorem cStart_known : Measurable[cF m prep 0] (cStart m prep) := by
  have h1 : Measurable[groundFiltration (St N n p q) (Fin m) 0]
      fun ω : GroundSpace (St N n p q) (Fin m) ↦ ω.1 := measurable_prep
  exact (h1.comp (A897RecallCompletion.pull_measurable
    (measurePreserving_ofCompl (μ := groundMeasure (I := Fin m) prep)).measurable 0)).mono
    (compl_le_aug 0) le_rfl

theorem map_cStart : (cμ m prep).map (cStart m prep) = prep := by
  rw [show cStart m prep = Prod.fst ∘ ofCompl (groundMeasure (I := Fin m) prep) from rfl,
    ← Measure.map_map measurable_fst measurable_ofCompl,
    show cμ m prep = (groundMeasure (I := Fin m) prep).completion from rfl,
    (measurePreserving_ofCompl (μ := groundMeasure (I := Fin m) prep)).map_eq, map_prep]

theorem measurableSet_physical :
    MeasurableSet {s : St N n p q | PhysicalMindState s} := by
  simp only [PhysicalMindState, ofPred_and, ofPred_forall]
  refine (MeasurableSet.iInter fun i ↦ ?_).inter (MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun l ↦ ?_)
  · exact measurableSet_le measurable_const (measurable_pi_apply _)
  · exact measurableSet_le measurable_const (measurable_pi_apply _)

end Ground

/-! ### The runs -/

section Runs
variable (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : Fin N) (prep : Measure (St N n p q)) [IsProbabilityMeasure prep]
  (hphys : ∀ᵐ s ∂prep, PhysicalMindState s) {z : ℝ} (hz : 0 ≤ z)

/-- **The group at a command.** -/
def cGroup : PrimitiveGroup (cμ m prep) (cF m prep) Unit (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ Fin p)
    (fun _ ↦ Fin q) (Fin m) where
  member _ := I
  admission _ := hI
  start _ := cStart m prep
  start_measurable _ := (cStart_known m prep).stronglyMeasurable
  start_physical _ := by
    have h : ∀ᵐ s ∂((cμ m prep).map (cStart m prep)), PhysicalMindState s := by
      rw [map_cStart]; exact hphys
    exact ae_of_ae_map ((cStart_known m prep).mono ((cF m prep).le 0) le_rfl).aemeasurable h
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := choiceWorld inp I.sensed (fun _ ↦ z) measurable_const fun _ ↦ hz

/-- **The complete native run at a command.** -/
def cRun : CompleteExperiment (A := Unit) (N := fun _ ↦ N) (n := fun _ ↦ n) (V := fun _ ↦ Fin p)
    (Λ := fun _ ↦ Fin q) (cHB m prep) :=
  A897NativeProbability.LocalComplete.completeRun (cNull m prep) (cGroup I hI inp prep hphys hz)

theorem cRun_start : ∀ᵐ ω ∂(cμ m prep),
    (cRun I hI inp prep hphys hz).observed.path () 0 ω = cStart m prep ω := by
  filter_upwards [A897NativeProbability.allHorizonObserved_start (hB := cHB m prep) (cNull m prep)
    (cGroup I hI inp prep hphys hz)] with ω h
  exact h ()

theorem cRun_presented :
    Presented (fun _ ↦ I) (cRun I hI inp prep hphys hz) (choicePres I inp hz) (fun _ ↦ ()) where
  member _ := rfl
  floor := A897NativeProbability.LocalComplete.complete_floorOnly _
  zeta := measurable_const
  input := .of_forall fun _ _ _ _ ↦ rfl

theorem cRun_enter :
    (cμ m prep).map (fun ω ↦ (primitives (cRun I hI inp prep hphys hz) (fun _ ↦ ()) ω).1) =
      prep.map enterOf := by
  refine map_primitives_enter _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  rw [Measure.map_congr (cRun_start I hI inp prep hphys hz), map_cStart]

end Runs

/-! ### The choice input family -/

/-- The command clipped to `[0, 1]`. -/
def clamp01 (z : ℝ) : ℝ := max 0 (min 1 z)

theorem clamp01_of_mem {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : clamp01 z = z := by
  simp [clamp01, hz.1, hz.2]

/-- **The calibrated input family** of the choice instrument: the clipped command on the input
content. -/
def choiceFamily (inp : Fin N) (sensed : Finset (Fin N)) : InputFamily N where
  u z _ := choiceInput inp sensed (clamp01 z)
  meas _ := measurable_const
  bound := 1
  le_bound z _ := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_choiceInput_le inp sensed (le_max_left _ _) i).trans
      (max_le zero_le_one (min_le_left _ _))
  nonneg z _ := fun i ↦ choiceInput_nonneg inp sensed (le_max_left _ _) i
  lip := 1
  lipschitz z z' _ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    simp only [Pi.sub_apply, choiceInput, Real.norm_eq_abs, NNReal.coe_one, one_mul]
    split_ifs
    · have h1 := abs_max_sub_max_le_max (0 : ℝ) (min 1 z) 0 (min 1 z')
      have h2 := abs_min_sub_min_le_max (1 : ℝ) z 1 z'
      simp only [sub_self, abs_zero] at h1 h2
      exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))
    · simp

/-! ### The first-choice record of an action slot -/

section Record
variable {M : ℕ} {lab : Fin M → Fin N} {H : ℝ≥0}

open Classical in
theorem firstChoice_inr_iff {s : ActionSlot (Fin N)}
    (hs : ∀ a j, s = (a, Sum.inl j) → a ≤ H ∧ j ∈ range lab) :
    firstChoice lab H s ∈ range Sum.inr ↔ SlotFull s := by
  obtain ⟨a, x⟩ := s
  rcases x with j | u
  · obtain ⟨haH, k, hk⟩ := hs a j rfl
    have hlab : labelOf lab j = some (Classical.choose (⟨k, hk⟩ : ∃ k, lab k = j)) := by
      simp only [labelOf, show ∃ k, lab k = j from ⟨k, hk⟩, dite_true]
    simp only [firstChoice, hlab, haH, ↓reduceIte, mem_range]
    simp [SlotFull]
  · cases u
    simp [firstChoice, SlotFull]

theorem firstChoice_label_iff (hlabi : Function.Injective lab) {s : ActionSlot (Fin N)}
    (hs : ∀ a j, s = (a, Sum.inl j) → a ≤ H ∧ j ∈ range lab) (l : Fin M) :
    firstChoice lab H s ∈ Sum.inr '' ({l} ×ˢ univ) ↔ s.2 = Sum.inl (lab l) := by
  obtain ⟨a, x⟩ := s
  rcases x with j | u
  · obtain ⟨haH, k, hk⟩ := hs a j rfl
    subst hk
    simp only [firstChoice, labelOf_lab hlabi k, haH, ↓reduceIte]
    constructor
    · rintro ⟨⟨k', t⟩, ⟨hk', -⟩, he⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at he
      simp only [mem_singleton_iff] at hk'
      rw [← he.1, hk']
    · intro he
      simp only [Sum.inl.injEq] at he
      exact ⟨(k, _), ⟨hlabi he, mem_univ _⟩, rfl⟩
  · cases u
    simp [firstChoice]

end Record

/-! ### Every realization -/

section Realizations
variable {M : ℕ}

/-- The first action slot of a native run, when full, holds an output label recorded by `H`. -/
theorem aslot_output [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : Fin m → ℝ≥0 → Ω → ℝ}
    {hB : BrownianFiltration μ ℱ B} (E : NExp hB N n p q) (H : ℝ≥0) (ω : Ω) {a : ℝ} {j : Fin N}
    (h : (E.observed.records H ω () false).val.val 0 = (a, Sum.inl j)) :
    a ≤ H ∧ (E.observed.member ()).reads.outputs j = true := by
  rw [aslot_eq_event (H := H) E ω] at h
  revert h
  rcases he : ((aSched (H := H) E ω).search 0).event with _ | ⟨a', j'⟩
  · intro h
    simp [emptyActionSlot] at h
  · intro h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, haH, hg⟩ := ((aSched (H := H) E ω).search 0).attained _ _ he
    rw [residualGuard_qualifies] at hg
    refine ⟨haH, ?_⟩
    by_contra hout
    have h2 := hg.2
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
      ↓reduceIte] at h2
    rw [ite_eq_right hout] at h2
    norm_num at h2

/-- A realization's start law is physical. -/
theorem prep_physical {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
    {prep : Measure (St N n p q)} (R : A961NativeCoding.NativeGround I prep) :
    ∀ᵐ s ∂prep, PhysicalMindState s := by
  rw [← R.start, ae_map_iff ((R.E.observed.adapted () 0).measurable.mono (R.ℱ.le 0)
    le_rfl).aemeasurable measurableSet_physical]
  filter_upwards [R.E.observed.physical] with ω h using h () 0

set_option maxHeartbeats 800000 in
-- The corollary assembles the canonical ground, the bound and the law of every realization.
open Classical in
/-- **The finite Baire bounds for every native realization** (P3-14 (2) on the choice instrument).
For an admitted learner of any finite architecture and a deadline `H`, there are functions of the
command `z ∈ [0, 1]`, of class `2𝔫_H + 2` for the probability of any first action by `H` and of
class `2𝔫_H + 3` for that of each recorded label, which every native realization at every command
has as its first-action probabilities. -/
theorem choice_baire (L : CLearner M) (hL : L.Admitted) (H : ℝ≥0) :
    ∃ G : unitInterval → ℝ, BaireClass (2 * nH H (L.inst.pause true).toNNReal + 2) G ∧
      ∃ Gl : Fin M → unitInterval → ℝ,
        (∀ l, BaireClass (2 * nH H (L.inst.pause true).toNNReal + 3) (Gl l)) ∧
        ∀ (z : unitInterval) (Q : Measure (ChoiceRecord M H)),
          ChoiceRealization L.inst L.inp L.lab H (L.prep : Measure (St L.N L.n L.p L.q)) z Q →
            (Q (range Sum.inr)).toReal = G z ∧
              ∀ l, (Q (Sum.inr '' ({l} ×ˢ univ))).toReal = Gl l z := by
  by_cases hphys : ∀ᵐ s ∂(L.prep : Measure (St L.N L.n L.p L.q)), PhysicalMindState s
  swap
  · refine ⟨0, baireClass_const _ 0, fun _ ↦ 0, fun _ ↦ baireClass_const _ 0,
      fun z Q R ↦ absurd (prep_physical R.toNativeGround) hphys⟩
  by_cases hN : L.N = 0
  · refine ⟨0, baireClass_const _ 0, fun _ ↦ 0, fun _ ↦ baireClass_const _ 0, fun z Q R ↦ ?_⟩
    have hrec := R.record
    have hm : Measurable fun ω ↦ firstChoice L.lab H
        (slot0 (R.E.observed.records H ω () false).val) :=
      (measurable_firstChoice L.lab H).comp (measurable_aslot R.E.observed H)
    have hempty : ∀ S : Set (ChoiceRecord M H), S ⊆ range Sum.inr →
        (fun ω ↦ firstChoice L.lab H (slot0 (R.E.observed.records H ω () false).val)) ⁻¹' S = ∅
            := by
      intro S hS
      ext ω
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hω
      obtain ⟨y, hy⟩ := hS hω
      simp only [firstChoice, slot0] at hy
      rcases hx : ((R.E.observed.records H ω () false).val.val 0).2 with j | u
      · exact absurd j.2 (by omega)
      · rw [hx] at hy
        simp at hy
    have hS1 : MeasurableSet (range (Sum.inr : Fin M × Icc (0 : ℝ) H → ChoiceRecord M H)) :=
      measurableSet_range_inr
    refine ⟨?_, fun l ↦ ?_⟩
    · rw [← hrec, Measure.map_apply hm hS1, hempty _ subset_rfl]
      simp
    · have hl : MeasurableSet (Sum.inr '' ({l} ×ˢ univ) : Set (ChoiceRecord M H)) :=
        MeasurableSet.inr_image ((measurableSet_singleton l).prod MeasurableSet.univ)
      rw [← hrec, Measure.map_apply hm hl, hempty _ (image_subset_range _ _)]
      simp
  have : NeZero L.N := ⟨hN⟩
  set I := L.inst
  have hI : HSInstanceAdmission I := A699Shared.hsAdmissionOfFinite hL.1
  set ρ := (I.pause true).toNNReal
  have hρ : I.pause true = ρ := (Real.coe_toNNReal _ (hL.1.pause_positive true).le).symm
  set prep : Measure (St L.N L.n L.p L.q) := (L.prep : Measure (St L.N L.n L.p L.q))
  set E : unitInterval → NExp (cHB L.m prep) L.N L.n L.p L.q := fun z ↦
    cRun I hI L.inp prep hphys z.2.1
  have hbound := baire_bound I hI (choiceFamily L.inp I.sensed) H (cNull L.m prep) hρ
    (fun _ ↦ cStart L.m prep) (fun _ ↦ (cStart_known L.m prep).stronglyMeasurable)
    (.of_forall fun _ ↦ continuous_const) E (fun _ ↦ rfl)
    (fun _ ↦ A897NativeProbability.LocalComplete.complete_floorOnly _)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun z t ω ↦ by
      funext i
      change choiceInput L.inp I.sensed (z : ℝ) i = choiceInput L.inp I.sensed (clamp01 z) i
      rw [clamp01_of_mem z.2])
    (fun z ↦ cRun_start I hI L.inp prep hphys z.2.1)
  refine ⟨_, hbound.1, fun l z ↦ ((cμ L.m prep) {ω | (((E z).observed.records H ω () false).val.val
    0).2 = Sum.inl (L.lab l)}).toReal, fun l ↦ hbound.2 (L.lab l), fun z Q R ↦ ?_⟩
  -- the record law of the realization is that of the canonical run
  have hslot := nativeGround_slot_law R.toNativeGround hI L.inp z.2.1
    (.of_forall fun ω t i ↦ R.input t ω i) (cNull L.m prep)
    (E z) (cRun_presented I hI L.inp prep hphys z.2.1) (cRun_enter I hI L.inp prep hphys z.2.1) H
  have hQ : Q = ((cμ L.m prep).map fun ω ↦ ((E z).observed.records H ω () false).val.val 0).map
      (firstChoice L.lab H) := by
    rw [← R.record, ← hslot, Measure.map_map (measurable_firstChoice L.lab H)
      (measurable_aslot R.E.observed H)]
    rfl
  have hprop : ∀ ω a j, ((E z).observed.records H ω () false).val.val 0 = (a, Sum.inl j) →
      a ≤ H ∧ j ∈ range L.lab := by
    intro ω a j h
    obtain ⟨haH, hout⟩ := aslot_output (E z) H ω h
    exact ⟨haH, (hL.2.2.2 j).mp hout⟩
  have hma := measurable_aslot (E z).observed H
  have hS1 : MeasurableSet (range (Sum.inr : Fin M × Icc (0 : ℝ) H → ChoiceRecord M H)) :=
    measurableSet_range_inr
  refine ⟨?_, fun l ↦ ?_⟩
  · rw [hQ, Measure.map_apply (measurable_firstChoice L.lab H) hS1,
      Measure.map_apply hma ((measurable_firstChoice L.lab H) hS1)]
    congr 2
    ext ω
    simp only [mem_preimage, mem_ofPred_eq]
    exact firstChoice_inr_iff (hprop ω)
  · have hl : MeasurableSet (Sum.inr '' ({l} ×ˢ univ) : Set (ChoiceRecord M H)) :=
      MeasurableSet.inr_image ((measurableSet_singleton l).prod MeasurableSet.univ)
    rw [hQ, Measure.map_apply (measurable_firstChoice L.lab H) hl,
      Measure.map_apply hma ((measurable_firstChoice L.lab H) hl)]
    congr 2
    ext ω
    simp only [mem_preimage, mem_ofPred_eq]
    exact firstChoice_label_iff hL.2.2.1 (hprop ω) l

end Realizations

end
end MindFormal.A1067NativeFlowKernel

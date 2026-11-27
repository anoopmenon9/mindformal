import MindFormal.Chapters.Ch16.MarketEncounters
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.MarketReplay
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable firstSpace finiteOptionSpace
  finiteOptionSingleton

variable {A Price M : Type} {S : Type*} {N : A → ℕ}
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype Price] [MeasurableSpace Price] [MeasurableSingletonClass Price]
  [MeasurableSpace M] [MeasurableSpace S]

/-- A fresh encounter-chain state has just begun its offered or idle phase. -/
def IsEncounterMemory {deadline minimum : ℝ≥0}
    (m : ValidMemory M A N Price deadline minimum) : Prop :=
  m.val.2.2 = fresh m.val.2.2.1

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype Price]
  [MeasurableSpace Price] [MeasurableSingletonClass Price] [MeasurableSpace M] in
/-- Freshness is an ordinary age and finite-label condition. -/
theorem isEncounterMemory_iff {deadline minimum : ℝ≥0}
    (m : ValidMemory M A N Price deadline minimum) :
    IsEncounterMemory m ↔ m.val.2.2.2.1 = 0 ∧
      ∀ a, firstLabel (m.val.2.2.2.2 a) = none := by
  constructor
  · intro hm
    have h := congrArg Prod.snd hm
    exact ⟨congrArg Prod.fst h, fun a ↦ by
      have ha := congrFun (congrArg Prod.snd h) a
      simp only [fresh] at ha
      simp [ha, firstLabel]⟩
  · rintro ⟨ht, hh⟩
    change m.val.2.2 = (m.val.2.2.1, 0, fun _ ↦ none)
    refine Prod.ext rfl ?_
    refine Prod.ext ht ?_
    funext a
    have ha := hh a
    cases hs : m.val.2.2.2.2 a <;> simp [firstLabel, hs] at ha ⊢

omit [Fintype A] [MeasurableSingletonClass A] [Fintype Price]
  [MeasurableSingletonClass Price] in
/-- The fresh encounter-chain memories form a measurable set. -/
theorem isEncounterMemory_measurable [Finite A] (deadline minimum : ℝ≥0) :
    MeasurableSet {m : ValidMemory M A N Price deadline minimum | IsEncounterMemory m} := by
  simp only [isEncounterMemory_iff]
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun measurable_subtype_coe.snd.snd.snd.fst measurable_const
  · rw [show (fun m : ValidMemory M A N Price deadline minimum ↦
        ∀ a, firstLabel (m.val.2.2.2.2 a) = none) =
        ⋂ a, {m | firstLabel (m.val.2.2.2.2 a) = none} by
          apply Set.ext
          intro m
          constructor
          · intro h
            exact Set.mem_iInter.mpr h
          · intro h
            exact Set.mem_iInter.mp h]
    apply MeasurableSet.iInter
    intro a
    have hs : Measurable (fun m : ValidMemory M A N Price deadline minimum ↦
        m.val.2.2.2.2 a) :=
      (measurable_pi_apply a).comp measurable_subtype_coe.snd.snd.snd.snd
    exact measurableSet_eq_fun ((firstLabel_measurable (C := Fin (N a))).comp hs)
      measurable_const

/-- One finite menu lists every ordered pair. Valid market plans select
only distinct parties; unused list entries impose no restriction. -/
def pairLists (A : Type) [Fintype A] : List (List A) :=
  List.ofFn fun k : Fin (Fintype.card (A × A)) ↦
    [((Fintype.equivFin (A × A)).symm k).1, ((Fintype.equivFin (A × A)).symm k).2]

/-- The finite index corresponding to the offer's actual ordered pair. -/
def pairIndex (a b : A) : Fin (pairLists A).length :=
  ⟨(Fintype.equivFin (A × A)) (a,b), by
    simpa [pairLists] using ((Fintype.equivFin (A × A)) (a,b)).isLt⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The chosen menu index returns exactly the two specified parties. -/
theorem pairLists_index (a b : A) : (pairLists A)[pairIndex a b] = [a,b] := by
  simp [pairLists, pairIndex]

/-- The completion menu reads the outstanding pair or idle interval
from memory. Its bounds are the primitive valid-plan bounds. -/
def marketMenu (deadline minimum : ℝ≥0) (hm : 0 < minimum)
    (memory : S → ValidMemory M A N Price deadline minimum) (hmem : Measurable memory) :
    CompletionMenu S A (deadline : ℝ) where
  lists := pairLists A
  choice := fun x ↦ match (memory x).val.2.2.1 with
    | .inl offer => some (pairIndex offer.1 offer.2.1)
    | .inr _ => none
  choice_measurable := by
    have hchoice : Measurable (fun p : Plan A Price ↦ match p with
      | .inl offer => some (pairIndex offer.1 offer.2.1)
      | .inr _ => none) :=
      (measurable_of_countable _).sumElim measurable_const
    exact hchoice.comp (measurable_subtype_coe.comp hmem).snd.snd.fst
  idle := fun x ↦ match (memory x).val.2.2.1 with
    | .inl _ => 0
    | .inr t => t
  idle_measurable := by
    have hi : Measurable (fun p : Plan A Price ↦ match p with
      | .inl _ => (0 : ℝ≥0)
      | .inr t => t) := measurable_const.sumElim measurable_id
    exact hi.comp (measurable_subtype_coe.comp hmem).snd.snd.fst
  idle_le := by
    intro x
    have hv := (memory x).property.1
    cases hp : (memory x).val.2.2.1 with
    | inl offer => simp
    | inr idle =>
      simp only [PlanValid, hp] at hv
      simpa using hv.2
  minimum := minimum
  minimum_pos := hm
  minimum_le := by
    intro x hx
    have hv := (memory x).property.1
    cases hp : (memory x).val.2.2.1 with
    | inl offer => simp [hp] at hx
    | inr idle =>
      simp only [PlanValid, hp] at hv
      exact hv.1

variable [Nonempty A]
  {n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Source : Type*} [MeasurableSpace Source]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The existing capped native first-act read equals a fresh party's end. -/
theorem firstCompletion_partyEnd (deadline : ℝ≥0) {Memory : Type*} [MeasurableSpace Memory]
    (P : CurrentSegmentProgram A (deadline : ℝ) N n T Λ Memory Source)
    (p : P.State × Source) (a : A) :
    P.firstCompletion (a,false) p =
      partyEnd deadline none (((P.residual p).history (a,false)).val) := by
  cases hs : ((((P.residual p).history (a,false)).val).val 0).2 <;>
    simp [CurrentSegmentProgram.firstCompletion, partyEnd, firstSlot, hs, min_comm]

/-- From a fresh state the existing menu step ends exactly at the
market phase end on its computed native V records. -/
theorem stepDuration_phaseEnd (deadline minimum : ℝ≥0) (hm : 0 < minimum)
    (P : CurrentSegmentProgram A (deadline : ℝ) N n T Λ
      (ValidMemory M A N Price deadline minimum) Source)
    (p : P.State × Source) (hf : IsEncounterMemory p.1.2) :
    P.stepDuration (marketMenu deadline minimum hm Prod.snd measurable_snd) p =
      phaseEnd deadline p.1.2.val.2.2
        (fun a ↦ ((P.residual p).history (a,false)).val) := by
  have hphase := hf
  unfold IsEncounterMemory at hphase
  cases hp : p.1.2.val.2.2.1 with
  | inl offer =>
    simp only [CurrentSegmentProgram.stepDuration, marketMenu, hp]
    rw [pairLists_index]
    rw [hphase]
    simp only [phaseEnd, fresh, hp, length, tsub_zero,
      CurrentSegmentProgram.completionDuration, max_zero]
    rw [firstCompletion_partyEnd, firstCompletion_partyEnd]
  | inr idle =>
    simp only [CurrentSegmentProgram.stepDuration, marketMenu, hp]
    rw [hphase]
    simp [phaseEnd, fresh, hp, length]

end
end MindFormal.MarketReplay

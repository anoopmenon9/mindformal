import MindFormal.Run.GroupsWorld.NativePathCode
import MindFormal.Tools.GroupsWorld.OfferTime
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Countable window decoding of the actual two native records. Entry and
deadline flags select a side of each cut without suppressing invalid acts. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory Set
open scoped NNReal

def closedSlot {C : Type*} (t : ℝ≥0) (s : ActionSlot C) : ActionSlot C :=
  if slotTime s ≤ (t : WithTop ℝ≥0) then s else emptyActionSlot C

theorem measurable_closedSlot {C : Type*} [MeasurableSpace C] :
    Measurable fun p : ℝ≥0 × ActionSlot C ↦ closedSlot p.1 p.2 := by
  have ht : Measurable fun p : ℝ≥0 × ActionSlot C ↦ slotTime p.2 :=
    WithTop.measurable_coe.comp (measurable_snd.fst.real_toNNReal)
  exact measurable_snd.ite (measurableSet_le ht
    (WithTop.measurable_coe.comp measurable_fst)) measurable_const

def windowPrefix {A : Type*} {N : A → ℕ} (t : ℝ≥0) (h : NativeWindowCode A N)
    (a : A) (c : Bool) (j : ℕ) : ActionSlot (Fin (N a)) :=
  closedSlot t (h ⌈t⌉₊ a c j)

theorem measurable_windowPrefix {A : Type*} {N : A → ℕ} (a : A) (c : Bool) (j : ℕ) :
    Measurable fun p : ℝ≥0 × NativeWindowCode A N ↦ windowPrefix p.1 p.2 a c j := by
  have he : Measurable fun p : ℕ × NativeWindowCode A N ↦ p.2 p.1 a c j :=
    measurable_from_prod_countable_right fun k ↦ (measurable_pi_apply j).comp
      ((measurable_pi_apply c).comp ((measurable_pi_apply a).comp (measurable_pi_apply k)))
  exact measurable_closedSlot.comp (measurable_fst.prodMk
    (he.comp (measurable_fst.nat_ceil.prodMk measurable_snd)))

def encounterSlot {C : Type*} (entry : ℝ≥0) (exit : WithTop ℝ≥0)
    (entryBefore deadlineClosed : Bool) (s : ActionSlot C) : ActionSlot C :=
  if ((entry : ℝ) < s.1 ∨ entryBefore = true ∧ (entry : ℝ) = s.1) ∧
      (if deadlineClosed then slotTime s ≤ exit else slotTime s < exit) then
    (s.1 - entry, s.2) else emptyActionSlot C

theorem measurable_encounterSlot {C : Type*} [MeasurableSpace C]
    (entryBefore deadlineClosed : Bool) : Measurable fun p :
      (ℝ≥0 × WithTop ℝ≥0) × ActionSlot C ↦
        encounterSlot p.1.1 p.1.2 entryBefore deadlineClosed p.2 := by
  have ha : Measurable fun p : (ℝ≥0 × WithTop ℝ≥0) × ActionSlot C ↦ (p.1.1 : ℝ) :=
    measurable_fst.fst.coe_nnreal_real
  have ht : Measurable fun p : (ℝ≥0 × WithTop ℝ≥0) × ActionSlot C ↦ slotTime p.2 :=
    WithTop.measurable_coe.comp (measurable_snd.fst.real_toNNReal)
  have hentry := (measurableSet_lt ha measurable_snd.fst).union
    ((MeasurableSet.const (entryBefore = true)).inter
      (measurableSet_eq_fun ha measurable_snd.fst))
  have hexit : MeasurableSet {p : (ℝ≥0 × WithTop ℝ≥0) × ActionSlot C |
      if deadlineClosed then slotTime p.2 ≤ p.1.2 else slotTime p.2 < p.1.2} := by
    cases deadlineClosed
    · exact measurableSet_lt ht measurable_fst.snd
    · exact measurableSet_le ht measurable_fst.snd
  exact ((measurable_snd.fst.sub ha).prodMk measurable_snd.snd).ite
    (hentry.inter hexit) measurable_const

def encounterWindows {A : Type*} {N : A → ℕ}
    (entry : ℝ≥0) (exit : WithTop ℝ≥0) (entryBefore deadlineClosed : Bool)
    (h : NativeWindowCode A N) : NativeWindowCode A N := fun k a c j ↦
  encounterSlot entry exit entryBefore deadlineClosed
    (windowPrefix (offerTime entry exit k) h a c j)

theorem measurable_encounterWindows {A : Type*} {N : A → ℕ}
    (entryBefore deadlineClosed : Bool) : Measurable fun p :
      (ℝ≥0 × WithTop ℝ≥0) × NativeWindowCode A N ↦
        encounterWindows p.1.1 p.1.2 entryBefore deadlineClosed p.2 := by
  apply Measurable.of_eval
  intro k
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro c
  apply Measurable.of_eval
  intro j
  exact (measurable_encounterSlot entryBefore deadlineClosed).comp
    (measurable_fst.prodMk ((measurable_windowPrefix a c j).comp
      ((measurable_offerTime.comp (measurable_fst.prodMk measurable_const)).prodMk
        measurable_snd)))

namespace PrimitiveGroup.NativeContinuation
variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

theorem windowPrefix_identifies (r : NativeContinuation G hB) (t : ℝ≥0) (ω : Ω)
    (a : A) (c : Bool) (j : ℕ) :
    windowPrefix t (r.windowCode ω) a c j = (r.records t ω a c).val.val j := by
  have h := congrArg (fun h : ClockHistories (N a) ↦ (h c).val.val j)
    (r.records_prefix (Nat.le_ceil t) ω a)
  exact h.symm

theorem encounterWindows_identifies (r : NativeContinuation G hB)
    (entry : ℝ≥0) (exit : WithTop ℝ≥0) (entryBefore deadlineClosed : Bool)
    (ω : Ω) (k : ℕ) (a : A) (c : Bool) (j : ℕ) :
    encounterWindows entry exit entryBefore deadlineClosed (r.windowCode ω) k a c j =
      encounterSlot entry exit entryBefore deadlineClosed
        ((r.records (offerTime entry exit k) ω a c).val.val j) := by
  unfold encounterWindows
  rw [r.windowPrefix_identifies]

end PrimitiveGroup.NativeContinuation
end
end MindFormal.GroupsWorld

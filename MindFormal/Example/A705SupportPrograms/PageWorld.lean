import MindFormal.Example.PageBank

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7's lesson and computation world for the PG3.1 controller (the 25.1 bank's own mind).
The world presents the lesson's displays, returns `.001` to the most recent act during the
lesson, reads the first act of the probe window as the choice of address, and then presents each
requested gate of the chosen record's interface. It never evaluates a gate. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The teaching pulse's duration. -/
def dTeach : ℝ := 1 / 10 ^ 8
/-- The probe opens after the one-unit display, the pulse and the `.3` blank. -/
def tProbe : ℝ := 1 + dTeach + 3 / 10
/-- The query deadline, `.08` after the probe opens. -/
def tDead : ℝ := tProbe + 8 / 100
/-- (PG3.2) the teaching intensity. -/
def uTeach : ℝ := 22 / (5 / 1000 * (1 / 100) * (358 / 1000) * dTeach)

/-- Relation allowance at gate `j` after the lesson: `W_j = 46(1.03)^j`; not the residue. -/
def gateRelation (j : ℕ) : ℝ := 46 * (103 / 100) ^ j
/-- Sensory scale at gate `j`: `U_j = 100(1 + W_j)`. -/
def gateScale (j : ℕ) : ℝ := 100 * (1 + gateRelation j)

theorem gateRelation_ge (j : ℕ) : 46 ≤ gateRelation j := by
  have h : (1 : ℝ) ≤ (103 / 100) ^ j := one_le_pow₀ (by norm_num)
  unfold gateRelation; linarith

theorem gateRelation_succ (j : ℕ) : gateRelation (j + 1) = 103 / 100 * gateRelation j := by
  unfold gateRelation; rw [pow_succ]; ring

/-- A record's interface: how many gates it requests, and the two operand bits it presents
after any list of returned bits. It copies and routes; it evaluates nothing. -/
structure Interface where
  gates : ℕ
  operands : List Bool → Bool × Bool

/-- The lesson's phases: display, pulse, blank, probe, closed. -/
def phase (t : ℝ) : Fin 5 :=
  if t ≤ 1 then 0 else if t ≤ 1 + dTeach then 1 else if t ≤ tProbe then 2
  else if t ≤ tDead then 3 else 4

/-- The lesson's base display in each phase; `k` is the taught address. -/
def baseInput (k : Fin 3) : Fin 5 → Fin 3 → ℝ
  | 0 => ![600, 0, 0]
  | 1 => fun i ↦ if i = k then uTeach else 0
  | 2 => 0
  | 3 => ![1, 0, 0]
  | 4 => 0

/-- During the lesson the most recent act's content receives `.001`; before any act, zero. -/
def returnInput : Option (Fin 3) → Fin 3 → ℝ
  | none => 0
  | some c => fun i ↦ if i = c then 1 / 1000 else 0

/-- The world's finite modes: a lesson phase with the most recent act, a requested gate of
scale index `j` with its operands, or nothing. -/
abbrev Mode (G : ℕ) := (Fin 5 × Option (Fin 3)) ⊕ (Fin G × Bool × Bool) ⊕ Unit

/-- The finite menu of received inputs. -/
def menu (k : Fin 3) {G : ℕ} : Mode G → Fin 3 → ℝ
  | .inl (p, c) => if p = 4 then 0 else baseInput k p + returnInput c
  | .inr (.inl (j, b₁, b₂)) => PageDelivery.gateInput (gateScale j) b₁ b₂
  | .inr (.inr _) => 0

theorem uTeach_pos : 0 < uTeach := by unfold uTeach dTeach; norm_num

theorem menu_nonneg (k : Fin 3) {G : ℕ} (m : Mode G) : 0 ≤ menu k m := by
  rcases m with ⟨p, c⟩ | ⟨j, b₁, b₂⟩ | _
  · simp only [menu]
    split_ifs
    · exact le_rfl
    · have hb : 0 ≤ baseInput k p := by
        intro i; fin_cases p <;> fin_cases i <;> simp [baseInput] <;>
          split_ifs <;> simp [uTeach_pos.le]
      have hr : 0 ≤ returnInput c := by
        intro i; rcases c with _ | c <;> simp [returnInput]; split_ifs <;> norm_num
      exact add_nonneg hb hr
  · have h := (PageDelivery.gate_delivery_positive
      (show (0 : ℝ) < gateScale j by unfold gateScale; linarith [gateRelation_ge j]) b₁ b₂).1
    exact h
  · exact le_rfl

/-- The discrete reading of a strict-past history: the phase of the read time, and for each of
the first `K` slots whether its time lies in the probe window, and its label. -/
abbrev Reading (K : ℕ) := Fin 5 × (Fin K → Bool) × (Fin K → Fin 3 ⊕ Unit)

def inWindow (τ : ℝ) : Bool := decide (tProbe ≤ τ ∧ τ ≤ tDead)

def reading (K : ℕ) (t : ℝ) (h : FiniteActionHistory (Fin 3)) : Reading K :=
  (phase t, fun j ↦ inWindow (h.val j).1, fun j ↦ (h.val j).2)

/-- A slot holds the probe act: a recorded act inside the probe window. -/
def IsProbe {K : ℕ} (w : Fin K → Bool) (l : Fin K → Fin 3 ⊕ Unit) (j : Fin K) : Prop :=
  w j = true ∧ (l j).isLeft = true

/-- The probe act: the first recorded act inside the probe window. -/
def probeSlot {K : ℕ} (w : Fin K → Bool) (l : Fin K → Fin 3 ⊕ Unit) : Option (Fin K) :=
  if h : ∃ j, IsProbe w l j then some (Fin.find (IsProbe w l) h) else none

/-- The most recent recorded act's content (slots are chronological). -/
def lastAct {K : ℕ} (l : Fin K → Fin 3 ⊕ Unit) : Option (Fin 3) :=
  ((List.finRange K).filterMap fun j ↦ (l j).getLeft?).getLast?

/-- The bit a slot returns: `C` is one, `A`, `B` and an empty slot zero. -/
def slotBit {K : ℕ} (l : Fin K → Fin 3 ⊕ Unit) (j : ℕ) : Bool :=
  if h : j < K then (match l ⟨j, h⟩ with | .inl c => c == 2 | .inr _ => false) else false

/-- The number of recorded acts after the probe act. -/
def gateCount {K : ℕ} (l : Fin K → Fin 3 ⊕ Unit) (p : Fin K) : ℕ :=
  (Finset.univ.filter fun j : Fin K ↦ p < j ∧ (l j).isLeft = true).card

/-- The bits returned after the probe act, in order. -/
def returnedBits {K : ℕ} (l : Fin K → Fin 3 ⊕ Unit) (p : Fin K) : List Bool :=
  (List.range (gateCount l p)).map fun i ↦ slotBit l (p.val + 1 + i)

/-- The router. Before a probe act: the lesson until the deadline, nothing after it. After the
probe act with label `c`, the record at address `c` presents its next requested gate. -/
def mode (K : ℕ) (rec : Fin 3 → Interface) (G : ℕ) (hG : ∀ c, (rec c).gates ≤ G) :
    Reading K → Mode G
  | (p, w, l) =>
    match probeSlot w l with
    | none => if p = 4 then .inr (.inr ()) else .inl (p, lastAct l)
    | some s =>
      match l s with
      | .inr _ => .inr (.inr ())
      | .inl c =>
        let bits := returnedBits l s
        if hm : bits.length < (rec c).gates then
          .inr (.inl (⟨bits.length, (hm.trans_le (hG c))⟩, (rec c).operands bits))
        else .inr (.inr ())

theorem phase_measurable : Measurable phase := by
  unfold phase
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem inWindow_measurable : Measurable inWindow := by
  have : inWindow = fun τ ↦ if τ ∈ Icc tProbe tDead then true else false := by
    funext τ; simp [inWindow, Set.mem_Icc]
  rw [this]
  exact Measurable.ite measurableSet_Icc measurable_const measurable_const

theorem reading_measurable (K : ℕ) : Measurable (Function.uncurry (reading K)) := by
  have hslot (j : Fin K) : Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦ p.2.val j.val) :=
    ((measurable_pi_apply j.val).comp measurable_subtype_coe).comp measurable_snd
  have hw : Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦
      fun j : Fin K ↦ inWindow (p.2.val j.val).1) :=
    measurable_pi_iff.mpr fun j ↦ inWindow_measurable.comp (hslot j).fst
  have hl : Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦
      fun j : Fin K ↦ (p.2.val j.val).2) :=
    measurable_pi_iff.mpr fun j ↦ (hslot j).snd
  exact (phase_measurable.comp measurable_fst).prodMk (hw.prodMk hl)

/-- The lesson world's data: taught address `k`, the three records, a common gate cap `G`,
and the number `K` of slots read. -/
structure Lesson where
  taught : Fin 3
  records : Fin 3 → Interface
  cap : ℕ
  cap_ge : ∀ c, (records c).gates ≤ cap
  slots : ℕ

def Lesson.select (L : Lesson) (t : ℝ) (h : FiniteActionHistory (Fin 3)) :
    Fin (Fintype.card (Mode L.cap)) :=
  Fintype.equivFin (Mode L.cap) (mode L.slots L.records L.cap L.cap_ge (reading L.slots t h))

theorem Lesson.select_measurable (L : Lesson) : Measurable (Function.uncurry L.select) :=
  (measurable_of_finite (fun x ↦ Fintype.equivFin (Mode L.cap)
    (mode L.slots L.records L.cap L.cap_ge x))).comp (reading_measurable L.slots)

def Lesson.inputs (L : Lesson) : Fin (Fintype.card (Mode L.cap)) → Fin 3 → ℝ :=
  Page.menu L.taught ∘ (Fintype.equivFin (Mode L.cap)).symm

theorem Lesson.inputs_nonneg (L : Lesson) (k : Fin (Fintype.card (Mode L.cap))) :
    0 ≤ L.inputs k := Page.menu_nonneg L.taught _

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The PG3.1 controller in the lesson world: the 25.1 bank's own mind (parameters fixed by
`ς` alone), its zero start with empty event histories, eighteen independent positive
innovations, and this constructed causal world. -/
def experiment (L : Lesson) (ς : ℝ) (hς : 0 < ς)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    StateExperiment Ω 3 2 Unit Unit (PageFamily.Coord 3) :=
  PageFamily.experiment (PageBank.parameters ς hς) G hG H L.inputs L.inputs_nonneg L.select
    L.select_measurable

/-- The lesson world as a constructed world of the bank's mind. -/
def world (L : Lesson) (ς : ℝ) (hς : 0 < ς) (G : EquationGround Ω (PageFamily.Coord 3)) :
    ConstructedWorld (PageFamily.mind (PageBank.parameters ς hς)) G :=
  PageFamily.world (PageBank.parameters ς hς) G L.inputs L.inputs_nonneg L.select L.select_measurable

/-- The empty program indexes the bank's block lemmas; it routes nothing. -/
def noProgram : PageBank.Program 0 0 := ⟨Fin.elim0, Fin.elim0⟩

theorem experiment_eq (L : Lesson) (ς : ℝ) (hς : 0 < ς)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    experiment L ς hς G hG H = PageBank.experimentWorld noProgram ς hς G hG H (world L ς hς G) :=
  rfl

/-- On the solver's full-measure set the input is the menu at the router's reading of the
original native record's strict past. -/
theorem input_from_record (L : Lesson) (ς : ℝ) (hς : 0 < ς)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (ω : Ω) (hω : (experiment L ς hς G hG H).own.data.toPhysicalNoiseData.Good ω)
    (B : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (B : ℝ)) :
    ((experiment L ς hς G hG H).supportHistory ω).input t =
      Page.menu L.taught (mode L.slots L.records L.cap L.cap_ge (reading L.slots t (actionPast t
        ((((experiment L ς hς G hG H).supportHistory ω).toFinite B).coupledHistory false).val))) := by
  have he := PageFamily.input_from_native_history (PageBank.parameters ς hς) G hG H
    (world L ς hς G) ω hω B t ht
  refine he.trans ?_
  change Page.menu L.taught ((Fintype.equivFin (Mode L.cap)).symm (Fintype.equivFin (Mode L.cap)
    (mode L.slots L.records L.cap L.cap_ge (reading L.slots t (actionPast t _))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end
end MindFormal.A705SupportPrograms.Page

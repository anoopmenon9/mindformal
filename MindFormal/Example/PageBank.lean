import MindFormal.Example.PageRun
set_option linter.style.header false

/-! PG1.14a–b: the admitted three-content bank and its finite mark interface.
The interface only copies returned labels to marks and routes operands. -/
namespace MindFormal.PageBank
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The bank's primitive coefficients; its delivery is the original L30a map. -/
def parameters (s : ℝ) (hs : 0 < s) : PageFamily.Parameters 3 where
  activity := ⟨100, 1, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  a := 1 / 1000
  m := 1 / 200
  s := s
  rate := 1
  β := 99 / 100
  awareness := 3 / 20
  attention := 1 / 5
  action := 3 / 10
  pause := fun focus ↦ if focus then 1 / 20 else 1 / 5
  outputs := fun _ ↦ true
  saturated := true
  κ := PageDelivery.delivery
  a_pos := by norm_num
  m_pos := by norm_num
  s_pos := hs
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := by norm_num
  pause_pos := fun focus ↦ by cases focus <;> norm_num
  κ_nonnegative := PageDelivery.delivery_nonnegative

/-- A finite NOR program specifies only marks, their starting bits and gate
addresses. The received-world rule below never evaluates NOR. -/
structure Program (M n : ℕ) where
  initial : Fin M → Bool
  gates : Fin n → Fin M × Fin M × Fin M

/-- Relation allowance at gate j; this is not the residue function. -/
def relationScale (j : ℕ) : ℝ := 5 * (103 / 100) ^ j

/-- Sensory scale at gate j. -/
def inputScale (j : ℕ) : ℝ := 100 * (1 + relationScale j)

theorem relationScale_ge (j : ℕ) : 5 ≤ relationScale j := by
  have h : (1 : ℝ) ≤ (103 / 100) ^ j := one_le_pow₀ (by norm_num)
  dsimp [relationScale]
  linarith

theorem inputScale_ge (j : ℕ) : 600 ≤ inputScale j := by
  dsimp [inputScale]
  linarith [relationScale_ge j]

/-- None denotes the header; some none denotes completion; some (some gate)
denotes a gate and the two bits copied from its operand marks. -/
abbrev Mode (n : ℕ) := Option (Option (Fin n × Bool × Bool))

/-- A finite input menu covers every history, including histories with wrong
labels or too many acts. Completion supplies zero. -/
def menu {n : ℕ} : Mode n → Fin 3 → ℝ
  | none => PageDelivery.header
  | some none => 0
  | some (some (j, b₁, b₂)) => PageDelivery.gateInput (inputScale j) b₁ b₂

theorem menu_nonnegative {n : ℕ} (mode : Mode n) : 0 ≤ menu mode := by
  rcases mode with _ | (_ | ⟨j, b₁, b₂⟩)
  · intro i
    fin_cases i <;> norm_num [menu, PageDelivery.header]
  · exact le_rfl
  · exact (PageDelivery.gate_delivery_positive
      ((by norm_num : (0 : ℝ) < 600).trans_le (inputScale_ge j)) b₁ b₂).1

/-- Walk through the received gate acts, copying C as one and A/B as zero.
At the first absent act, present that gate's current operand bits. -/
def route {M n : ℕ} (P : Program M n)
    (labels : Fin (n + 1) → Fin 3 ⊕ Unit) (marks : Fin M → Bool) :
    List (Fin n) → Option (Fin n × Bool × Bool)
  | [] => none
  | j :: js => match labels j.succ with
    | .inr _ => some (j, marks (P.gates j).1, marks (P.gates j).2.1)
    | .inl c => route P labels
        (Function.update marks (P.gates j).2.2 (c == 2)) js

/-- Discard the header's first act, then route the finite program. -/
def mode {M n : ℕ} (P : Program M n)
    (labels : Fin (n + 1) → Fin 3 ⊕ Unit) : Mode n :=
  match labels 0 with
  | .inr _ => none
  | .inl _ => some (route P labels P.initial (List.finRange n))

/-- The world reads only a finite prefix of received labels. -/
def labels {n : ℕ} (h : FiniteActionHistory (Fin 3)) (j : Fin (n + 1)) : Fin 3 ⊕ Unit :=
  (h.val j).2

theorem labels_measurable {n : ℕ} :
    Measurable (labels (n := n)) := by
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j.val).comp measurable_subtype_coe).snd

/-- Finite indexing identifies this menu with the shared family's menu. -/
def select {M n : ℕ} (P : Program M n)
    (_t : ℝ) (h : FiniteActionHistory (Fin 3)) : Fin (Fintype.card (Mode n)) :=
  Fintype.equivFin (Mode n) (mode P (labels h))

theorem select_measurable {M n : ℕ} (P : Program M n) :
    Measurable (Function.uncurry (select P)) :=
  (measurable_of_finite (fun x ↦ Fintype.equivFin (Mode n) (mode P x))).comp
    (labels_measurable.comp measurable_snd)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The bank's original StateExperiment: admission, causal world, world bound
and zero start are constructed, for every finite program and positive loading. -/
def experiment {M n : ℕ} (P : Program M n) (s : ℝ) (hs : 0 < s)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) : StateExperiment Ω 3 2 Unit Unit (PageFamily.Coord 3) :=
  PageFamily.experiment (parameters s hs) G hG H
    (menu ∘ (Fintype.equivFin (Mode n)).symm)
    (fun _ ↦ menu_nonnegative _) (select P) (select_measurable P)

/-- The same bank mind and zero start on any constructed world of the class.
The program indexes its routing specification, not a restriction on the world. -/
def experimentWorld {M n : ℕ} (_P : Program M n) (s : ℝ) (hs : 0 < s)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld (PageFamily.mind (parameters s hs)) G) :
    StateExperiment Ω 3 2 Unit Unit (PageFamily.Coord 3) :=
  PageFamily.experimentWorld (parameters s hs) G hG H W

/-- The constructed world's read is exactly the finite routing rule, before
the original ConstructedWorld applies its strict-past restriction. -/
theorem world_read {M n : ℕ} (P : Program M n) (s : ℝ) (hs : 0 < s)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (t : ℝ) (h : FiniteActionHistory (Fin 3)) (ω : Ω) :
    (experiment P s hs G hG H).world.world t h ω = menu (mode P (labels h)) := by
  change menu ((Fintype.equivFin (Mode n)).symm
    (Fintype.equivFin (Mode n) (mode P (labels h)))) = _
  rw [Equiv.symm_apply_apply]

end
end MindFormal.PageBank

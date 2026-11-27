import MindFormal.Run.EncounterKernel
import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false

namespace MindFormal
noncomputable section
open scoped BigOperators
open FiniteDecision
attribute [local instance] Classical.propDecidable

namespace MarkedMass
variable {R B D : Type*} [Fintype R] [Fintype B] [Fintype D]
  [DecidableEq B] [DecidableEq D]

/-- Restrict the same completed mark law to a free encounter with the
specified act profile. Zero-mass profiles are retained. -/
def cell (free : R → Bool) (act : R → B) (b : B) : R → Bool :=
  fun r ↦ free r && decide (act r = b)

omit [Fintype B] in
/-- Every free act cell has nonnegative mass in the declared finite law. -/
theorem cell_nonnegative (M : MarkedMass R) (free : R → Bool) (act : R → B) (b : B) :
    0 ≤ M.accepted (cell free act b) := by
  apply Finset.sum_nonneg
  intro r _
  split_ifs <;> first | exact M.nonnegative r | exact le_rfl

/-- A finite conditional record law from the same joint mark law. The
declared null record specifies its version on null conditioning cells;
it is not evidence about an unobserved counterfactual experiment. -/
def recordChannel (M : MarkedMass R) (free : R → Bool) (act : R → B)
    (record : R → D) (nullRecord : D) (b : B) (d : D) : ℝ :=
  if 0 < M.accepted (cell free act b) then M.price (cell free act b) record d
  else if d = nullRecord then 1 else 0

omit [Fintype B] in
/-- Conditional records form a probability law in every cell, including
the declared Dirac version when the conditioning cell has zero mass. -/
theorem recordChannel_probability (M : MarkedMass R) (free : R → Bool) (act : R → B)
    (record : R → D) (nullRecord : D) (b : B) :
    Probability (M.recordChannel free act record nullRecord b) := by
  unfold recordChannel
  split_ifs with h
  · exact M.accepted_price_normalized _ _ h
  · exact ⟨fun d ↦ by dsimp; split_ifs <;> norm_num, by simp⟩

omit [Fintype B] [Fintype D] in
/-- The channel disintegrates the free joint act/record law, including
null act cells. Thus acts and feedback are not supplied independently. -/
theorem recordChannel_joint (M : MarkedMass R) (free : R → Bool) (act : R → B)
    (record : R → D) (nullRecord : D) (b : B) (d : D) :
    M.price free (fun r ↦ (act r, record r)) (b,d) =
      M.price free act b * M.recordChannel free act record nullRecord b d := by
  let c := M.accepted (cell free act b)
  let v := ∑ r, if free r = true ∧ act r = b ∧ record r = d then M.mass r else 0
  have hc : 0 ≤ c := M.cell_nonnegative free act b
  have hv : 0 ≤ v := Finset.sum_nonneg fun r _ ↦ by
    split_ifs <;> first | exact M.nonnegative r | exact le_rfl
  have hvc : v ≤ c := by
    apply Finset.sum_le_sum
    intro r _
    simp only [cell, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> first | exact le_rfl | exact M.nonnegative r | simp_all
  have hleft : M.price free (fun r ↦ (act r, record r)) (b,d) = v / M.accepted free := by
    simp only [price, Prod.mk.injEq, v]
  have hact : M.price free act b = c / M.accepted free := by
    simp only [price, c, accepted, cell, Bool.and_eq_true, decide_eq_true_eq]
  have hrec : M.price (cell free act b) record d = v / c := by
    simp only [price, cell, Bool.and_eq_true, decide_eq_true_eq, and_assoc, v, c]
  rw [hleft, hact, recordChannel]
  change v / M.accepted free = c / M.accepted free *
    (if 0 < c then M.price (cell free act b) record d else if d = nullRecord then 1 else 0)
  by_cases h : 0 < c
  · rw [ite_eq_left h, hrec]
    field_simp
  · have hc0 : c = 0 := le_antisymm (le_of_not_gt h) hc
    have hv0 : v = 0 := le_antisymm (hvc.trans_eq hc0) hv
    simp [hc0, hv0]

end MarkedMass

/-- OM2's finite stage instrument. C is the declared full outcome
alphabet; the native application uses Option C so no-act remains present.
Records and acts are reads of one mark, with a declared null-cell version. -/
structure StageInstrument (R A C D : Type*) where
  free : R → Bool
  act : R → A → C
  record : R → A → D
  nullRecord : D

/-- A free stage flow constructed from a single joint completed law.
Positive free mass is precisely OM1.1's normalization hold. -/
structure StageFlow (R A C D : Type*) [Fintype R] where
  marks : MarkedMass R
  instrument : StageInstrument R A C D
  positive : 0 < marks.accepted instrument.free

namespace StageFlow
variable {R A C D : Type*} [Fintype R] [Fintype A] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq C] [DecidableEq D]
variable (S : StageFlow R A C D)

/-- The free joint-act law retains dependence between players. -/
def joint : (A → C) → ℝ := S.marks.price S.instrument.free S.instrument.act

/-- Actual marginal act probabilities, not an externally chosen profile. -/
def marginal (i : A) : C → ℝ :=
  S.marks.price S.instrument.free (fun r ↦ S.instrument.act r i)

omit [Fintype D] [DecidableEq D] in
/-- Positive free mass normalizes the actual joint-act law. -/
theorem joint_probability : Probability S.joint :=
  S.marks.accepted_price_normalized _ _ S.positive

omit [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D] in
/-- Every actual marginal is normalized by that same positive free mass. -/
theorem marginal_probability (i : A) : Probability (S.marginal i) :=
  S.marks.accepted_price_normalized _ _ S.positive

/-- Conditional player record given the complete act profile, from the
same free marked flow used for joint acts. -/
def channel (i : A) : (A → C) → D → ℝ :=
  S.marks.recordChannel S.instrument.free S.instrument.act
    (fun r ↦ S.instrument.record r i) S.instrument.nullRecord

omit [Fintype C] [DecidableEq A] in
/-- Every player channel row is a probability law, with its declared
version on null act profiles. -/
theorem channel_probability (i : A) (s : A → C) : Probability (S.channel i s) :=
  S.marks.recordChannel_probability _ _ _ _ _

omit [Fintype C] [Fintype D] [DecidableEq A] in
/-- The actual free joint act/record mass is the actual act mass times
the constructed conditional record row. -/
theorem channel_joint (i : A) (s : A → C) (d : D) :
    S.marks.price S.instrument.free
      (fun r ↦ (S.instrument.act r, S.instrument.record r i)) (s,d) =
      S.joint s * S.channel i s d :=
  S.marks.recordChannel_joint _ _ _ _ _ _

/-- Opponents' profiles have no redundant own-action coordinate. -/
abbrev Opponents (i : A) := {j : A // j ≠ i} → C

/-- Insert the declared own act in an opponents' profile. -/
def insert (i : A) (a : C) (s : Opponents (C := C) i) : A → C :=
  fun j ↦ if h : j = i then a else s ⟨j,h⟩

/-- The stage-game feedback operator L for player i and own act a.
Its rows are the constructed conditional record probabilities. -/
def feedback (i : A) (a : C) : (Opponents (C := C) i → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun b := fun d ↦ ∑ s, b s * S.channel i (insert i a s) d
  map_add' b c := by ext d; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r b := by ext d; simp [Finset.mul_sum, mul_assoc]

/-- Independent opponents under the actual marginal profile, used only
inside tests that separately require product joint play. -/
def opponents (i : A) (s : Opponents (C := C) i) : ℝ :=
  ∏ j, S.marginal j.val (s j)

omit [Fintype D] [DecidableEq D] in
/-- The product of actual opponent marginals is a probability law;
product play is separately required by the tests that use it. -/
theorem opponents_probability (i : A) : Probability (S.opponents i) := by
  constructor
  · intro s
    exact Finset.prod_nonneg fun j _ ↦ (S.marginal_probability j.val).1 (s j)
  · unfold opponents
    rw [← Fintype.prod_sum]
    simp only [(S.marginal_probability _).2, Finset.prod_const_one]

omit [Fintype D] in
/-- OM2.5 on the native finite feedback channel, with its actual
opponents' law. Equality of predicted records is exactly the kernel fiber. -/
theorem feedback_iff (i : A) (a : C) (belief : Opponents (C := C) i → ℝ) :
    S.feedback i a belief = S.feedback i a (S.opponents i) ↔
      belief - S.opponents i ∈ LinearMap.ker (S.feedback i a) :=
  feedback_fiber _ _ _

end StageFlow
end
end MindFormal

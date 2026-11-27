import MindFormal.Example.A617Choice.Native
import MindFormal.Chapters.Ch13.DescribedFramingTests

set_option linter.style.header false

/-! 16.20.5: the deduction task's mind and its four query preparations.

Contents: `0, 1` the two primary ports; `2` the loss wording of the deduction
task; `3, 4` the ambiguous bet's comparative gain and loss codes (the known bet
as zero); `5, 6` the ambiguous and the known bet's owned-loss codes (the owned
balance as zero); `7` red, `8` black, `9` black-or-yellow, `10` red-or-yellow,
the four bets and the only outputs. The query `q` is red versus black (`false`)
or black-or-yellow versus red-or-yellow (`true`); the reference `owned` is the
known bet (`false`) or the owned balance (`true`). -/
namespace MindFormal.A792EllsbergWording
noncomputable section
open Set A617Choice
open scoped BigOperators

/-- The learned gain curve `G(h) = h/(1+h)` (PI5b.11; 16.18.2's corner). -/
abbrev Gc : ℝ → ℝ := DescribedChoice.framingGainCorner
/-- The learned loss curve `L(h) = 2h/(1+h)` (PI5b.11; 16.18.2's corner). -/
abbrev Lc : ℝ → ℝ := DescribedChoice.framingLossCorner

/-- The represented receipt deviation `h = 30/90` at stake one. -/
def h : ℝ := 1 / 3
/-- The known bet's deduction: red `1/3`, black-or-yellow `2/3`. -/
def known (q : Bool) : ℝ := if q then 2 / 3 else 1 / 3
/-- The two represented compositions' deductions, at equal paired weights. -/
def deduction (q : Bool) (j : Fin 2) : ℝ := if j = 0 then known q - h else known q + h
/-- The support of one comparison unit (PI5b.8's `χ`). -/
def χ : ℝ := 1 / 10

/-- Each bet's own output content. -/
def knownPort (q : Bool) : Fin 11 := if q then 9 else 7
def ambPort (q : Bool) : Fin 11 := if q then 10 else 8

/-- The comparative reference, equal paired weights: the ambiguous bet's
better composition reads `G(h)/2`, its worse one `L(h)/2`; the known bet
compares as zero. -/
def gainValue : ℝ := Gc h / 2
def lossValue : ℝ := Lc h / 2
/-- The owned reference: each bet's mean deduction read on the loss curve. -/
def ownedAmb (q : Bool) : ℝ := ∑ j : Fin 2, (1 / 2) * Lc (deduction q j)
def ownedKnown (q : Bool) : ℝ := Lc (known q)

/-- The learned reads into the bets, the same in every preparation: the
comparative codes at `±3`, the owned codes at `-1`; nothing else, the loss
wording included, has an outgoing relation. -/
def link (i j : Fin 11) : ℝ :=
  if i = 8 ∨ i = 10 then (if j = 3 then 3 else if j = 4 then -3 else if j = 5 then -1 else 0)
  else if i = 7 ∨ i = 9 then (if j = 6 then -1 else 0) else 0

/-- The recruited codes' activities: each code carries its comparison value
at its own calibration (comparative `χ/3`, owned `χ`), so that with its read
it adds `χ` times its value to its bet's support. -/
def codeAct (owned q : Bool) (i : Fin 11) : ℝ :=
  if owned then (if i = 5 then χ * ownedAmb q else if i = 6 then χ * ownedKnown q else 0)
  else (if i = 3 then χ / 3 * gainValue else if i = 4 then χ / 3 * lossValue else 0)

/-- Whether content `i` is a code the reference recruits. -/
def recruited (owned : Bool) (i : Fin 11) : Prop :=
  if owned then i = 5 ∨ i = 6 else i = 3 ∨ i = 4

instance (owned : Bool) (i : Fin 11) : Decidable (recruited owned i) := by
  unfold recruited; split <;> infer_instance

/-- The query's received input: the loss wording `1/5`, each offered bet
`1/4`, each recruited code its retrieval `x + 1/10`, all else zero. -/
def input (owned q : Bool) (i : Fin 11) : ℝ :=
  if i = 2 then 1 / 5
  else if i = knownPort q ∨ i = ambPort q then 1 / 4
  else if recruited owned i then codeAct owned q i + 1 / 10 else 0

/-- The prepared activities: the loss wording, the recruited codes and the
two offered bets; every other content at zero. -/
def act (owned q : Bool) (i : Fin 11) : ℝ :=
  if i = 2 then 1 / 10
  else if i = knownPort q then 3 / 20 - (if owned then χ * ownedKnown q else 0)
  else if i = ambPort q then
    3 / 20 + (if owned then -(χ * ownedAmb q) else χ * (gainValue - lossValue))
  else codeAct owned q i

theorem curve_values :
    Gc h = 1 / 4 ∧ Lc h = 1 / 2 ∧ Lc 0 = 0 ∧ Lc (2 / 3) = 4 / 5 ∧ Lc 1 = 1 := by
  norm_num [DescribedChoice.framingGainCorner, DescribedChoice.framingLossCorner, h]

theorem value_numbers :
    gainValue = 1 / 8 ∧ lossValue = 1 / 4 ∧ ownedAmb false = 2 / 5 ∧ ownedAmb true = 3 / 4 ∧
      ownedKnown false = 1 / 2 ∧ ownedKnown true = 4 / 5 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := curve_values
  have hk : known false = 1 / 3 ∧ known true = 2 / 3 := by norm_num [known]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gainValue, h1]; norm_num
  · rw [lossValue, h2]; norm_num
  · simp only [ownedAmb, deduction, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, hk.1]
    rw [show (1 : ℝ) / 3 - h = 0 by norm_num [h], show (1 : ℝ) / 3 + h = 2 / 3 by norm_num [h],
      h3, h4]
    norm_num
  · simp only [ownedAmb, deduction, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, hk.2]
    rw [show (2 : ℝ) / 3 - h = h by norm_num [h], show (2 : ℝ) / 3 + h = 1 by norm_num [h], h2, h5]
    norm_num
  · rw [ownedKnown, hk.1]; exact h2
  · rw [ownedKnown, hk.2]; exact h4

/-- The four preparations' activities, evaluated. -/
theorem act_values :
    act false false = ![0, 0, 1 / 10, 1 / 240, 1 / 120, 0, 0, 3 / 20, 11 / 80, 0, 0] ∧
    act false true = ![0, 0, 1 / 10, 1 / 240, 1 / 120, 0, 0, 0, 0, 3 / 20, 11 / 80] ∧
    act true false = ![0, 0, 1 / 10, 0, 0, 1 / 25, 1 / 20, 1 / 10, 11 / 100, 0, 0] ∧
    act true true = ![0, 0, 1 / 10, 0, 0, 3 / 40, 2 / 25, 0, 0, 7 / 100, 3 / 40] := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := value_numbers
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [act, codeAct, knownPort, ambPort, g1, g2, g3, g4, g5, g6, χ] <;> norm_num

/-- The four preparations' inputs, evaluated. -/
theorem input_values :
    input false false = ![0, 0, 1 / 5, 5 / 48, 13 / 120, 0, 0, 1 / 4, 1 / 4, 0, 0] ∧
    input false true = ![0, 0, 1 / 5, 5 / 48, 13 / 120, 0, 0, 0, 0, 1 / 4, 1 / 4] ∧
    input true false = ![0, 0, 1 / 5, 0, 0, 7 / 50, 3 / 20, 1 / 4, 1 / 4, 0, 0] ∧
    input true true = ![0, 0, 1 / 5, 0, 0, 7 / 40, 9 / 50, 0, 0, 1 / 4, 1 / 4] := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := value_numbers
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [input, recruited, codeAct, knownPort, ambPort, g1, g2, g3, g4, g5, g6, χ] <;> norm_num

theorem act_nonneg (owned q : Bool) (i : Fin 11) : 0 ≤ act owned q i := by
  obtain ⟨a1, a2, a3, a4⟩ := act_values
  cases owned <;> cases q <;> simp only [a1, a2, a3, a4] <;> fin_cases i <;> norm_num

theorem input_nonneg (owned q : Bool) : 0 ≤ input owned q := by
  obtain ⟨a1, a2, a3, a4⟩ := input_values
  intro i
  cases owned <;> cases q <;> simp only [a1, a2, a3, a4] <;> fin_cases i <;> norm_num

/-- The prepared state: the learned reads, the query's activities, every
value bank and every trace at zero. -/
def prep (owned q : Bool) : PhysicalState 11 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl ij => link ij.1 ij.2
    | .inr (.inl i) => act owned q i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 0,
    ⟨fun i ↦ act_nonneg owned q i, fun _ _ ↦ le_rfl⟩⟩

/-- The deduction task's mind: the admitted description family on eleven
contents with drive and learning coupling `e`, original noise `s` on every
row, pool floor `1/10`, cutoff `1/10`, action bar `1/100`, attention bar `1`,
both refractory periods one, and the four bets its only outputs, read on
activity and value together. -/
def params {e s : ℝ} (he : 0 < e) (hs : 0 < s) : PageFamily.Parameters 11 where
  activity := ⟨1, 1 / 10, 1 / 10, one_pos, by norm_num, by norm_num, by norm_num⟩
  a := e
  m := e
  s := s
  rate := 1
  β := 1 / 2
  awareness := 0
  attention := 1
  action := 1 / 100
  pause := fun _ ↦ 1
  outputs := fun i ↦ decide (7 ≤ i.val)
  saturated := false
  κ := DescriptionFamily.primaryMap 11 (by norm_num)
  a_pos := he
  m_pos := he
  s_pos := hs
  rate_pos := one_pos
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := le_rfl
  attention_nonneg := zero_le_one
  action_nonneg := by norm_num
  pause_pos := fun _ ↦ one_pos
  κ_nonnegative := fun _ hu b ↦ hu _

/-- The mind. -/
abbrev mindOf {e s : ℝ} (he : 0 < e) (hs : 0 < s) :=
  DescriptionFamily.mind (params he hs) false false

end
end MindFormal.A792EllsbergWording

import Mathlib
set_option linter.style.header false

/-! The supplied prizes and pictures and a finite common randomization.
An order permutation is chosen for each block. Four critical blocks and
four filler blocks per session give eighty trials; five sessions give four
hundred. Filler cards use the same gamble table with a different frame.
This declares a compatible protocol, not an estimate of the human law. -/
namespace MindFormal.ChanceControls.Protocol
noncomputable section

abbrev Trial := Fin 400
abbrev Session := Fin 5
abbrev Pair := Fin 10
abbrev Plan := (Session → Fin 8 → Equiv.Perm Pair) ×
  ((Trial → Bool) × ((Session → Fin 80) × (Session → Fin 24)))

def prize (i : Fin 5) : ℝ := 5 - (i.val : ℝ) / 4
def chance (i : Fin 5) : ℝ := (7 + (i.val : ℝ)) / 24
def high : Pair → Fin 5 := ![0, 2, 0, 0, 0, 1, 1, 1, 2, 3]
def low : Pair → Fin 5 := ![2, 4, 4, 1, 3, 2, 3, 4, 3, 4]
def gap (q : Pair) : ℝ := chance (low q) - chance (high q)
def pool (q : Pair) : ℝ :=
  3/5 + 2/5 + (prize (high q) + prize (low q))/100 + (6/5)*gap q

def session (j : Trial) : Session := ⟨j.val / 80, by have := j.isLt; omega⟩
def block (j : Trial) : Fin 8 := ⟨(j.val % 80)/10, by omega⟩
def withinBlock (j : Trial) : Pair := ⟨j.val % 10, Nat.mod_lt _ (by decide)⟩
def pair (p : Plan) (j : Trial) : Pair := p.1 (session j) (block j) (withinBlock j)
def side (p : Plan) (j : Trial) : Bool := p.2.1 j
def filler (j : Trial) : Bool := decide (4 ≤ (block j).val)
def selected (p : Plan) (s : Session) : Trial :=
  ⟨80*s.val + (p.2.2.1 s).val, by have := s.isLt; have := (p.2.2.1 s).isLt; omega⟩
def spinner (p : Plan) (s : Session) : Fin 24 := p.2.2.2 s
def position (swapped : Bool) (role : Fin 2) : Fin 2 :=
  if swapped then 1-role else role
def gamble (p : Plan) (j : Trial) (pos : Fin 2) : Fin 5 :=
  if pos = position (side p j) 0 then high (pair p j) else low (pair p j)

def washStart (j : Trial) : ℝ := 1000*(j.val : ℝ) + 1000000*((session j).val : ℝ)
def prepStart (j : Trial) : ℝ := washStart j + 200
def queryStart (j : Trial) : ℝ := washStart j + 600
def paymentTime (s : Session) : ℝ := 1080000*(s.val : ℝ)+79900

theorem position_involutive (b : Bool) (i : Fin 2) : position b (position b i) = i := by
  cases b <;> fin_cases i <;> rfl

theorem position_injective (b : Bool) : Function.Injective (position b) :=
  Function.LeftInverse.injective (position_involutive b)

theorem table_bounds (q : Pair) :
    0 < gap q ∧ gap q ≤ 1/6 ∧
      4 ≤ prize (low q) ∧ prize (high q) ≤ 5 ∧
      1 < pool q ∧ pool q ≤ 129/100 := by
  fin_cases q <;> norm_num [gap, prize, chance, high, low, pool]

theorem critical_table (q : Fin 3) :
    gap (q.castAdd 7) = ![1/12, 1/12, 1/6] q ∧
    pool (q.castAdd 7) = ![239/200, 237/200, 129/100] q ∧
    prize (high (q.castAdd 7)) = ![5, 9/2, 5] q ∧
    prize (low (q.castAdd 7)) = ![9/2, 4, 4] q := by
  fin_cases q <;> norm_num [gap, prize, chance, high, low, pool]

theorem query_horizon (j : Trial) :
    0 ≤ washStart j ∧ queryStart j + 1 < (5000001 : ℝ) := by
  have hj : (j.val : ℝ) ≤ 399 := by exact_mod_cast (show j.val ≤ 399 by omega)
  have h0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hs : ((session j).val : ℝ) ≤ 4 := by
    exact_mod_cast (show (session j).val ≤ 4 by have := (session j).isLt; omega)
  have hs0 : (0 : ℝ) ≤ (session j).val := Nat.cast_nonneg _
  dsimp [washStart, queryStart]
  constructor <;> linarith

theorem payment_after (p : Plan) (s : Session) :
    queryStart (selected p s) + 1 < paymentTime s ∧ paymentTime s + 1 < 5000001 := by
  have hj : ((p.2.2.1 s).val : ℝ) ≤ 79 := by
    exact_mod_cast (show (p.2.2.1 s).val ≤ 79 by have := (p.2.2.1 s).isLt; omega)
  have hs : (s.val : ℝ) ≤ 4 := by exact_mod_cast (show s.val ≤ 4 by omega)
  have hsel : session (selected p s) = s := by
    apply Fin.ext
    dsimp [session, selected]
    have := (p.2.2.1 s).isLt
    omega
  unfold queryStart washStart
  rw [hsel]
  dsimp [selected, paymentTime]
  push_cast
  constructor <;> linarith

theorem expected_money_table :
    (fun i : Fin 5 ↦ 48*(prize i*chance i)) = ![70, 76, 81, 85, 88] := by
  ext i
  fin_cases i <;> norm_num [prize, chance]

end
end MindFormal.ChanceControls.Protocol

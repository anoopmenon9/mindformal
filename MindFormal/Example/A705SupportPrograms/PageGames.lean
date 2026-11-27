import MindFormal.Example.A705SupportPrograms.PageWord
import MindFormal.Example.A705SupportPrograms.PageAmplitude

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.38's prepared strategy texts as finite machines on the 25.7 record: the beauty contest's
equilibrium-condition search and copy texts on the menu `0, 20, 80/7, 35`, and the centipede's
backward-induction evaluation and copy texts on the focal plans; the lessons that hold them. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set

/-- 19.38's finite beauty-contest menu: `0, 20, 80/7, 35`. -/
def menuVal : Fin 4 → ℝ := ![0, 20, 80 / 7, 35]

/-- One program for the beauty-contest texts. States `0–3` test whether menu candidate `q` solves
the symmetric equilibrium condition `(1 - γ)z = 0` at `γ = 2/3`, from the anchor down, and write
the first that does; `4` is done; `5–8` copy the prescribed menu number `q - 5`. -/
def beautyMachine : Machine (Fin 9) (Fin 4) where
  δ q a :=
    if hq : q.val < 4 then
      if (1 - 2 / 3 : ℝ) * menuVal ⟨q.val, hq⟩ = 0 then (4, ⟨q.val, hq⟩, .stay)
      else (⟨q.val - 1, by omega⟩, a, .stay)
    else if 5 ≤ q.val then (4, ⟨q.val - 5, by have := q.isLt; omega⟩, .stay)
    else (q, a, .stay)

/-- A beauty-contest text: the program's starting state, the anchor `35` on the tape. -/
def beautyText (q0 : Fin 9) : Machine.Config (Fin 9) (Fin 4) := ⟨q0, fun _ ↦ 3, 0⟩

theorem beauty_scan (q : ℕ) (hq : q < 4) (hq0 : 0 < q) (t : ℤ → Fin 4) (z : ℤ) :
    beautyMachine.step ⟨⟨q, by omega⟩, t, z⟩ = ⟨⟨q - 1, by omega⟩, t, z⟩ := by
  have hne : (1 - 2 / 3 : ℝ) * menuVal ⟨q, hq⟩ ≠ 0 := by
    interval_cases q <;> simp [menuVal] <;> norm_num
  simp only [Machine.step, beautyMachine, hq, dite_true, hne, ite_false, Function.update_eq_self,
    Move.shift, add_zero]

theorem beauty_found (t : ℤ → Fin 4) (z : ℤ) :
    beautyMachine.step ⟨0, t, z⟩ = ⟨4, Function.update t z 0, z⟩ := by
  simp [Machine.step, beautyMachine, menuVal, Move.shift]

theorem beauty_copy (q : ℕ) (hq : q < 9) (hq5 : 5 ≤ q) (t : ℤ → Fin 4) (z : ℤ) :
    beautyMachine.step ⟨⟨q, hq⟩, t, z⟩ = ⟨4, Function.update t z ⟨q - 5, by omega⟩, z⟩ := by
  have h4 : ¬ q < 4 := by omega
  simp [Machine.step, beautyMachine, h4, hq5, Move.shift]

theorem beauty_done (t : ℤ → Fin 4) (z : ℤ) : beautyMachine.step ⟨4, t, z⟩ = ⟨4, t, z⟩ := by
  simp [Machine.step, beautyMachine, Move.shift]

theorem beauty_done_iter (t : ℤ → Fin 4) (z : ℤ) (s : ℕ) :
    beautyMachine.step^[s] ⟨4, t, z⟩ = ⟨4, t, z⟩ :=
  Function.iterate_fixed (beauty_done t z) s

/-- The equilibrium-condition text tests `35`, `80/7`, `20` and `0` in four transitions and
writes `0`. -/
theorem zeroText_result : (beautyMachine.step^[4] (beautyText 3)).tape
    (beautyMachine.step^[4] (beautyText 3)).head = 0 := by
  have h3 := beauty_scan 3 (by norm_num) (by norm_num) (fun _ ↦ 3) 0
  have h2 := beauty_scan 2 (by norm_num) (by norm_num) (fun _ ↦ 3) 0
  have h1 := beauty_scan 1 (by norm_num) (by norm_num) (fun _ ↦ 3) 0
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  unfold beautyText
  rw [show (3 : Fin 9) = ⟨3, by norm_num⟩ from rfl, h3, h2, h1]
  rw [show (⟨1 - 1, by omega⟩ : Fin 9) = 0 from rfl, beauty_found]
  simp

/-- A copy text writes its prescribed number in one transition and then holds it. -/
theorem copyText_result (j : Fin 4) (s : ℕ) (hs : 1 ≤ s) :
    (beautyMachine.step^[s] (beautyText ⟨j.val + 5, by omega⟩)).tape
      (beautyMachine.step^[s] (beautyText ⟨j.val + 5, by omega⟩)).head = j := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  unfold beautyText
  rw [beauty_copy (j.val + 5) (by omega) (by omega), beauty_done_iter]
  simp

/-- The centipede's terminal cells: take at nodes 1–4, pass at node 4. -/
def cellFocal : Fin 5 → ℝ := ![2, 1, 4, 3, 6]
def cellPartner : Fin 5 → ℝ := ![1, 3, 2, 5, 4]

/-- Centipede program states: `inl (k, c)` evaluates node `k` (from 4 down to 1) with
continuation cell `c`; `inr (inl π)` copies plan `π`; `inr (inr ())` is done. -/
abbrev CState := (Fin 5 × Fin 5) ⊕ (Bool × Bool) ⊕ Unit

/-- One program for the centipede texts on the focal plan symbol `(pass at 1, pass at 3)`. The
backward-induction states compare, at node 4 the partner's take `5` with its pass `4`, at node 3 the
focal take `4` with the continuation, at node 2 the partner's take `3` with the continuation and at
node 1 the focal take `2` with the continuation, writing each focal decision. -/
def centipedeMachine : Machine CState (Bool × Bool) where
  δ q a := match q with
    | .inl (k, c) =>
      if k.val = 4 then (.inl (3, if cellPartner 4 < cellPartner 3 then 3 else 4), a, .stay)
      else if k.val = 3 then
        (if cellFocal c < cellFocal 2 then (.inl (2, 2), (a.1, false), .stay)
          else (.inl (2, c), (a.1, true), .stay))
      else if k.val = 2 then (.inl (1, if cellPartner c < cellPartner 1 then 1 else c), a, .stay)
      else if k.val = 1 then
        (if cellFocal c < cellFocal 0 then (.inr (.inr ()), (false, a.2), .stay)
          else (.inr (.inr ()), (true, a.2), .stay))
      else (.inr (.inr ()), a, .stay)
    | .inr (.inl π) => (.inr (.inr ()), π, .stay)
    | .inr (.inr _) => (.inr (.inr ()), a, .stay)

/-- A centipede text: its starting state, plan `(pass, pass)` on the tape. -/
def centipedeText (q0 : CState) : Machine.Config CState (Bool × Bool) := ⟨q0, fun _ ↦ (true, true), 0⟩

theorem centipede_done_iter (t : ℤ → Bool × Bool) (z : ℤ) (s : ℕ) :
    centipedeMachine.step^[s] ⟨.inr (.inr ()), t, z⟩ = ⟨.inr (.inr ()), t, z⟩ :=
  Function.iterate_fixed (by simp [Machine.step, centipedeMachine, Move.shift]) s

/-- The backward-induction text evaluates the four nodes and submits first take, `(take, take)`. -/
theorem inductionText_result :
    (centipedeMachine.step^[4] (centipedeText (.inl (4, 4)))).tape
      (centipedeMachine.step^[4] (centipedeText (.inl (4, 4)))).head = (false, false) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  simp [centipedeText, Machine.step, centipedeMachine, cellFocal, cellPartner, Move.shift]
  norm_num

/-- A copy text submits its prescribed plan in one transition and then holds it. -/
theorem copyPlan_result (π : Bool × Bool) (s : ℕ) (hs : 1 ≤ s) :
    (centipedeMachine.step^[s] (centipedeText (.inr (.inl π)))).tape
      (centipedeMachine.step^[s] (centipedeText (.inr (.inl π)))).head = π := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have : centipedeMachine.step (centipedeText (.inr (.inl π))) =
      ⟨.inr (.inr ()), Function.update (fun _ ↦ (true, true)) 0 π, 0⟩ := by
    simp [centipedeText, Machine.step, centipedeMachine, Move.shift]
  rw [this, centipede_done_iter]
  simp

/-- A lesson whose taught address is `k`, address `C` holding record `rC` and `A`, `B` record `rB`,
with eight spare record slots. -/
def textLesson (k : Fin 3) (rB rC : Interface) : Lesson where
  taught := k
  records := ![rB, rB, rC]
  cap := max rB.gates rC.gates
  cap_ge := fun c ↦ by
    fin_cases c
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_max_right _ _
  slots := max rB.gates rC.gates + 8

theorem textLesson_records_C (rB rC : Interface) : (textLesson 2 rB rC).records 2 = rC := rfl
theorem textLesson_records_B (rB rC : Interface) : (textLesson 1 rB rC).records 1 = rB := rfl

end
end MindFormal.A705SupportPrograms.Page

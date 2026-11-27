import MindFormal.Example.A678PracticeCounters.Data

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Rational interval checks on the complete original coefficients. These
are bounds on functions over boxes, with every binary focus retained;
they are not assumptions about successful native paths. -/
namespace MindFormal.A678PracticeCounters
noncomputable section
open Set

def valueCap (k : Fin 3) : ℚ := if k = 0 then 20 else 1 / 1000
def valueRate (k : Fin 3) : ℚ := if k = 0 then 2 else 1 / 1000000

def coefficientBox (k : Fin 3) : RationalMind.Var 2 1 Unit Unit → ℚ × ℚ
  | .inl (.inl _) => (-1 / 1000,1 / 1000)
  | .inl (.inr (.inr (.inl _))) => (-valueCap k,valueCap k)
  | .inl _ => (0,101 / 100)
  | .inr (.inl i) => (base k i,base k i + small)
  | .inr (.inr _) => (0,1)

def Checked (k : Fin 3) : Prop :=
  (∀ i j,
    let e := RExpr.bound (coefficientBox k) ((data k).driftE (.inl (i,j)))
    e.ok = true ∧ e.mag ≤ 1 / 10000) ∧
  (∀ i,
    let e := RExpr.bound (coefficientBox k)
      ((data k).driftE (.inr (.inr (.inl (i,0,())))))
    e.ok = true ∧ e.mag ≤ valueRate k)

instance (k : Fin 3) : Decidable (Checked k) := by
  unfold Checked
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks all coefficients over the finite coordinate sets.
theorem checked (k : Fin 3) : Checked k := by
  fin_cases k <;> decide +kernel

theorem coefficient_mem {k : Fin 3} {s : MindState (Fin 2) 1 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (1 / 1000) (valueCap k) s)
    (u q : Fin 2 → ℝ)
    (hu : ∀ i, (base k i : ℝ) ≤ u i ∧ u i ≤ (base k i : ℝ) + small)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    RExpr.InBox (coefficientBox k) (Sum.elim s (Sum.elim u q)) := by
  intro c
  rcases c with (ij | (i | (iba | il))) | (i | i)
  · obtain ⟨i,j⟩ := ij
    simpa [coefficientBox,mindRelation,neg_div] using abs_le.mp (hs.2.2.1 i j)
  · simpa [coefficientBox,mindActivity] using hs.1 i
  · obtain ⟨i,b,a⟩ := iba
    simpa [coefficientBox,mindValue] using abs_le.mp (hs.2.2.2 i b a)
  · obtain ⟨i,l⟩ := il
    simpa [coefficientBox,mindTrace] using hs.2.1 i l
  · simpa [coefficientBox] using hu i
  · rcases (show q i = 0 ∨ q i = 1 by simpa using hq i) with h | h <;>
      simp [coefficientBox,h]

theorem drift_bound {k : Fin 3} (c : CoordinateIndex (Fin 2) 1 Unit Unit)
    (K : ℚ)
    (hc : let e := RExpr.bound (coefficientBox k) ((data k).driftE c)
      e.ok = true ∧ e.mag ≤ K)
    {s : MindState (Fin 2) 1 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (1 / 1000) (valueCap k) s)
    (u q : Fin 2 → ℝ)
    (hu : ∀ i, (base k i : ℝ) ≤ u i ∧ u i ≤ (base k i : ℝ) + small)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    |assembledDrift (mind k).drift u q s c| ≤ (K : ℝ) := by
  have he := (RExpr.bound_sound (coefficientBox k) ((data k).driftE c)
    hc.1).1 _ (coefficient_mem hs u q hu hq)
  have hd := (data k).drift_eval (admissible k) u q s
    (fun i l ↦ (hs.2.1 i l).1) c
  change assembledDrift (mind k).drift u q s c = _ at hd
  rw [hd]
  exact (RExpr.abs_le_mag he).trans (Rat.cast_le.mpr hc.2)

def activityBox (k : Fin 3) (i : Fin 2) : ℚ × ℚ :=
  if k = 1 then (if i = 0 then (19 / 100,251 / 1000) else (99 / 1000,3 / 10))
  else if i = 0 then (999 / 1000,1001 / 1000) else (99 / 1000,101 / 1000)

def localBox (k : Fin 3) : RationalMind.Var 2 1 Unit Unit → ℚ × ℚ
  | .inl (.inl _) => (-3 / 10000,3 / 10000)
  | .inl (.inr (.inl i)) => activityBox k i
  | .inl (.inr (.inr (.inl (i,_,_)))) =>
      if k = 0 then (if i = 0 then (-6,6) else (4,16)) else (-3 / 1000000,3 / 1000000)
  | .inl (.inr (.inr (.inr (i,_)))) => activityBox k i
  | c => coefficientBox k c

def writerLow (k : Fin 3) (i j : Fin 2) : ℚ :=
  gainSize * (if k = 1 then
    (if i = 0 then (if j = 0 then 27 / 1000 else 14 / 1000)
    else if j = 0 then 95 / 100 else 49 / 100)
    else if i = 0 ∧ j = 1 then 5 / 100 else 0)

def writerHigh (k : Fin 3) (i j : Fin 2) : ℚ :=
  gainSize * (if k = 1 then
    (if i = 0 then (if j = 0 then 45 / 1000 else 53 / 1000)
    else if j = 0 then 13 / 10 else 155 / 100)
    else if i = 0 ∧ j = 1 then 6 / 100 else 100)

def LocalChecked (k : Fin 3) : Prop :=
  (∀ i j,
    let e := RExpr.bound (localBox k) ((data k).driftE (.inl (i,j)))
    e.ok = true ∧ writerLow k i j ≤ e.lo ∧ e.hi ≤ writerHigh k i j) ∧
  (k = 0 →
    let e := RExpr.bound (localBox k) ((data k).driftE (.inr (.inr (.inl (0,0,())))))
    e.ok = true ∧ 9 / 10 ≤ e.lo ∧ e.hi ≤ 11 / 10)

instance (k : Fin 3) : Decidable (LocalChecked k) := by
  unfold LocalChecked
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- These finite interval calculations include both original learning writers.
theorem local_checked (k : Fin 3) : LocalChecked k := by
  fin_cases k <;> decide +kernel

def TargetsChecked : Prop := ∀ i : Fin 2,
  let e := RExpr.bound (coefficientBox 1) ((data 1).targetE i)
  e.ok = true ∧ (if i = 0 then 7 / 1000 else 898 / 1000) ≤ e.lo ∧
    e.hi ≤ (if i = 0 then 11 / 1000 else 902 / 1000)

instance : Decidable TargetsChecked := by
  unfold TargetsChecked
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Reduction evaluates both complete normalization pools with rational endpoints.
theorem targets_checked : TargetsChecked := by decide +kernel

end
end MindFormal.A678PracticeCounters

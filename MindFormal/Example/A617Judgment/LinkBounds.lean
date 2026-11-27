import MindFormal.Example.A617Judgment.LinkData
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.LinkStrength
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators

/-- An absolute coefficient box, used only to close the original event. -/
def coefficientBox (z : Bool) : RationalMind.Var 4 2 Unit Unit → ℚ × ℚ
  | .inl (.inl _) => (-1001 / 100,1001 / 100)
  | .inl (.inr (.inr (.inl _))) => (-1 / 100,1 / 100)
  | .inl _ => (0,101 / 100)
  | .inr (.inl i) => (input z i,input z i + ReadWitness.slow)
  | .inr (.inr _) => (0,1)

def Checked (z strong : Bool) : Prop :=
  (∀ i j,
    let e := RExpr.bound (coefficientBox z) ((data z strong).driftE (.inl (i,j)))
    e.ok = true ∧ e.mag ≤ 1 / 1000000) ∧
  (∀ i b,
    let e := RExpr.bound (coefficientBox z)
      ((data z strong).driftE (.inr (.inr (.inl (i,b,())))))
    e.ok = true ∧ e.mag ≤ 1 / 1000000) ∧
  (∀ i,
    let e := RExpr.bound (coefficientBox z) ((data z strong).transformedE i)
    e.ok = true ∧ e.mag ≤ 100)

instance (z strong : Bool) : Decidable (Checked z strong) := by
  unfold Checked
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks every full coefficient over the finite index sets.
theorem checked (z strong : Bool) : Checked z strong := by
  cases z <;> cases strong <;> decide +kernel

theorem coefficient_mem {z : Bool} {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (1001 / 100) (1 / 100) s)
    (u q : Fin 4 → ℝ)
    (hu : ∀ i, (input z i : ℝ) ≤ u i ∧ u i ≤ (input z i : ℝ) + ReadWitness.slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    RExpr.InBox (coefficientBox z) (Sum.elim s (Sum.elim u q)) := by
  intro c
  rcases c with (ij | (i | (iba | il))) | (i | i)
  · obtain ⟨i,j⟩ := ij
    simpa [coefficientBox,mindRelation,neg_div] using abs_le.mp (hs.2.2.1 i j)
  · simpa [coefficientBox,mindActivity] using hs.1 i
  · obtain ⟨i,b,a⟩ := iba
    simpa [coefficientBox,mindValue,neg_div] using abs_le.mp (hs.2.2.2 i b a)
  · obtain ⟨i,l⟩ := il
    simpa [coefficientBox,mindTrace] using hs.2.1 i l
  · simpa [coefficientBox] using hu i
  · rcases (show q i = 0 ∨ q i = 1 by simpa using hq i) with h | h <;>
      simp [coefficientBox,h]

theorem drift_bound {z strong : Bool} (c : CoordinateIndex (Fin 4) 2 Unit Unit)
    (hc : let e := RExpr.bound (coefficientBox z) ((data z strong).driftE c)
      e.ok = true ∧ e.mag ≤ 1 / 1000000)
    {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (1001 / 100) (1 / 100) s)
    (u q : Fin 4 → ℝ)
    (hu : ∀ i, (input z i : ℝ) ≤ u i ∧ u i ≤ (input z i : ℝ) + ReadWitness.slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    |assembledDrift (mind z strong).drift u q s c| ≤ 1 / 1000000 := by
  have he := (RExpr.bound_sound (coefficientBox z) ((data z strong).driftE c)
    hc.1).1 _ (coefficient_mem hs u q hu hq)
  have ha := RExpr.abs_le_mag he
  have hb : ((RExpr.bound (coefficientBox z) ((data z strong).driftE c)).mag : ℝ) ≤
      ((1 / 1000000 : ℚ) : ℝ) := Rat.cast_le.mpr hc.2
  norm_num at hb
  have hd := (data z strong).drift_eval (data_admissible z strong) u q s
    (fun i l ↦ (hs.2.1 i l).1) c
  change assembledDrift (mind z strong).drift u q s c = _ at hd
  rw [hd]
  exact ha.trans hb

def winner (z strong : Bool) : Fin 4 := if strong then fresh z else old z

def loser (z strong : Bool) : Fin 4 := if strong then old z else fresh z

/-- All four contents, both values, every focus and both causal input values
remain in this sound target calculation. The cue lower bound will be proved
from its entering activity on the original event, not assumed on a path. -/
def targetBox (z strong : Bool) : RationalMind.Var 4 2 Unit Unit → ℚ × ℚ
  | .inl (.inl (i,j)) => (links z strong i j - 1 / 1000000,
      links z strong i j + 1 / 1000000)
  | .inl (.inr (.inl i)) => (if i = 2 then 299 / 1000 else 0,101 / 100)
  | .inl (.inr (.inr (.inl _))) => (-1 / 1000000,1 / 1000000)
  | c => coefficientBox z c

def low (strong : Bool) : ℚ := if strong then 1 / 5 else 3 / 100

def high (strong : Bool) : ℚ := if strong then 1 / 10 else 1 / 1000

def TargetsChecked (z strong : Bool) : Prop :=
  (let e := RExpr.bound (targetBox z strong) ((data z strong).targetE (winner z strong));
    e.ok = true ∧ low strong ≤ e.lo) ∧
  (let e := RExpr.bound (targetBox z strong) ((data z strong).targetE (loser z strong));
    e.ok = true ∧ e.hi ≤ high strong)

instance (z strong : Bool) : Decidable (TargetsChecked z strong) := by
  unfold TargetsChecked
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks every full coefficient over the finite index sets.
theorem targets_checked (z strong : Bool) : TargetsChecked z strong := by
  cases z <;> cases strong <;> decide +kernel

end
end MindFormal.A617Judgment.LinkStrength

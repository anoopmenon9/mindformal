import MindFormal.Example.A617Judgment.SequentialData
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators

def coefficientBox : RationalMind.Var 5 2 Unit Unit → ℚ × ℚ
  | .inl (.inl _) => (-401 / 100,401 / 100)
  | .inl (.inr (.inr (.inl _))) => (-1 / 100,1 / 100)
  | .inl _ => (0,101 / 100)
  | .inr (.inl _) => (0,2001)
  | .inr (.inr _) => (0,1)

def unscaledE (i j : Fin 5) : RExpr (RationalMind.Var 5 2 Unit Unit) :=
  RExpr.add
    (RExpr.smul (1-data.β) (RExpr.mul (data.presenceE j)
      (RExpr.sub (data.driveE i) (RationalMind.predictionE i))))
    (RExpr.smul data.β (RExpr.mul (RationalMind.actE i)
      (RExpr.sub (data.presenceE j) (RationalMind.relE i j))))

def Checked : Prop :=
  (∀ i j,
    let e := RExpr.bound coefficientBox (unscaledE i j)
    e.ok = true ∧ e.mag ≤ 2000) ∧
  (∀ i b,
    let e := RExpr.bound coefficientBox (data.driftE (.inr (.inr (.inl (i,b,())))))
    e.ok = true ∧ e.mag ≤ 1 / 100000000) ∧
  (∀ i,
    let e := RExpr.bound coefficientBox (data.transformedE i)
    e.ok = true ∧ e.mag ≤ 3000)

instance : Decidable Checked := by unfold Checked; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The finite kernel check retains every II / III coordinate and original mode.
theorem checked : Checked := by decide +kernel

theorem coefficient_mem {s : MindState (Fin 5) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (401 / 100) (1 / 100) s)
    (u q : Fin 5 → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2001)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    RExpr.InBox (coefficientBox) (Sum.elim s (Sum.elim u q)) := by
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

theorem relation_bound (i j : Fin 5)
    {s : MindState (Fin 5) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (401 / 100) (1 / 100) s)
    (u q : Fin 5 → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2001)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    |assembledDrift mind.drift u q s (.inl (i,j))| ≤ 1 / 100000000 := by
  have hc := checked.1 i j
  have he := (RExpr.bound_sound coefficientBox (unscaledE i j)
    hc.1).1 _ (coefficient_mem hs u q hu hq)
  have ha := RExpr.abs_le_mag he
  have hb : ((RExpr.bound coefficientBox (unscaledE i j)).mag : ℝ) ≤ 2000 :=
    Rat.cast_le.mpr hc.2
  have hge := data.eval_gainE admissible u q s (fun i l ↦ (hs.2.1 i l).1)
  have gain_bound (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
      |(data.drift admissible).gain z| ≤ 3 / 1000000000000 := by
    norm_num [RationalMind.drift,EquationInstance.drift,RationalMind.toInstance,data,
      FiveContent.data,ReadWitness.slow,Fin.sum_univ_two]
    have h0 : (0 : ℝ) ≤ min (z () 0) 1 := le_min (hz () 0) (by norm_num)
    have h1 : (0 : ℝ) ≤ min (z () 1) 1 := le_min (hz () 1) (by norm_num)
    rw [abs_of_nonneg (by linarith [h0,h1])]
    linarith [min_le_right (z () 0) (1 : ℝ),min_le_right (z () 1) (1 : ℝ)]
  have hga : |data.gainE.eval (Sum.elim s (Sum.elim u q))| ≤ 3 / 1000000000000 := by
    rw [hge]
    exact gain_bound _ (fun _ _ ↦ abs_nonneg _)
  have hd := data.drift_eval admissible u q s (fun i l ↦ (hs.2.1 i l).1) (.inl (i,j))
  change assembledDrift mind.drift u q s (.inl (i,j)) =
    (unscaledE i j).eval (Sum.elim s (Sum.elim u q)) *
      data.gainE.eval (Sum.elim s (Sum.elim u q)) at hd
  rw [hd,abs_mul]
  nlinarith [mul_le_mul (ha.trans hb) hga (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2000)]

theorem drift_bound (c : CoordinateIndex (Fin 5) 2 Unit Unit)
    (hc : let e := RExpr.bound (coefficientBox) ((data).driftE c)
      e.ok = true ∧ e.mag ≤ 1 / 100000000)
    {s : MindState (Fin 5) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (401 / 100) (1 / 100) s)
    (u q : Fin 5 → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2001)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    |assembledDrift (mind).drift u q s c| ≤ 1 / 100000000 := by
  have he := (RExpr.bound_sound (coefficientBox) ((data).driftE c)
    hc.1).1 _ (coefficient_mem hs u q hu hq)
  have ha := RExpr.abs_le_mag he
  have hb : ((RExpr.bound (coefficientBox) ((data).driftE c)).mag : ℝ) ≤
      ((1 / 100000000 : ℚ) : ℝ) := Rat.cast_le.mpr hc.2
  norm_num at hb
  have hd := (data).drift_eval (admissible) u q s
    (fun i l ↦ (hs.2.1 i l).1) c
  change assembledDrift (mind).drift u q s c = _ at hd
  rw [hd]
  exact ha.trans hb
end
end MindFormal.A617Judgment.Sequential

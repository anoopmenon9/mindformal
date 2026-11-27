import MindFormal.Example.A617Judgment.SequentialIntervals
import MindFormal.Run.A617Judgment.ActivityRanges
import MindFormal.Tools.A617Judgment.PulseBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

theorem point_mem {different boost : Bool} {k : Fin 4} {lo hi : Fin 5 → ℚ}
    {s : MindState (Fin 5) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (401 / 100) (1 / 100) s)
    (hW : ∀ i j, |mindRelation s i j - (links i j : ℝ)| ≤ 1 / 10000000)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 1 / 10000000)
    (hx : ∀ i, (lo i : ℝ) ≤ mindActivity s i ∧ mindActivity s i ≤ (hi i : ℝ))
    (u q : Fin 5 → ℝ)
    (hu : ∀ i, (levels different boost k i : ℝ) ≤ u i ∧
      u i ≤ (levels different boost k i : ℝ) + ReadWitness.slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    RExpr.InBox (pointBox different boost k lo hi) (Sum.elim s (Sum.elim u q)) := by
  intro c
  rcases c with (ij | (i | (iba | il))) | (i | i)
  · obtain ⟨i,j⟩ := ij
    have hh := abs_le.mp (hW i j)
    norm_num [pointBox,mindRelation]
    change -(1 / 10000000 : ℝ) ≤ s (.inl (i,j)) - (links i j : ℝ) ∧
      s (.inl (i,j)) - (links i j : ℝ) ≤ 1 / 10000000 at hh
    constructor <;> linarith [hh.1,hh.2]
  · exact hx i
  · obtain ⟨i,b,a⟩ := iba
    cases a
    simpa [pointBox,mindValue,neg_div] using abs_le.mp (hv i b)
  · simpa [pointBox,mindTrace] using hs.2.1 il.1 il.2
  · simpa [pointBox,Rat.cast_add] using hu i
  · rcases (show q i = 0 ∨ q i = 1 by simpa using hq i) with h | h <;>
      simp [pointBox,h]

theorem target_checked {box : RationalMind.Var 5 2 Unit Unit → ℚ × ℚ}
    {s : MindState (Fin 5) 2 Unit Unit} {u q : Fin 5 → ℝ} {i : Fin 5} {a b : ℚ}
    (hc : targetCheck box i a b)
    (hm : RExpr.InBox box (Sum.elim s (Sum.elim u q))) :
    (a : ℝ) ≤ normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) i ∧
    normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) i ≤ (b : ℝ) := by
  have he := (RExpr.bound_sound box (data.targetE i) hc.1).1 _ hm
  rw [data.eval_targetE admissible] at he
  have hσ : (data.drift admissible).activity.σ = 1 := by
    norm_num [RationalMind.drift,EquationInstance.drift,
      RationalMind.toInstance,data,FiveContent.data]
  have hg : (data.drift admissible).activity.g = (1 / 10000 : ℝ) := by
    norm_num [RationalMind.drift,EquationInstance.drift,
      RationalMind.toInstance,data,FiveContent.data]
  rw [hσ,hg] at he
  have hl : (a : ℝ) ≤ ((RExpr.bound box (data.targetE i)).lo : ℝ) := Rat.cast_le.mpr hc.2.1
  have hh : ((RExpr.bound box (data.targetE i)).hi : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr hc.2.2
  exact ⟨hl.trans he.1,he.2.trans hh⟩

theorem contrast_eval (s : MindState (Fin 5) 2 Unit Unit) (u q : Fin 5 → ℝ)
    (hp : ∀ i : Fin 5, (i=0 ∨ i=1) →
      0 < normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) i) :
    contrastE.eval (Sum.elim s (Sum.elim u q)) =
      normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) 0 -
      normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) 1 := by
  let J := assembledInputs mind.drift u q s
  have hbranch (i : Fin 5) (hi : i=0 ∨ i=1) : 0 ≤ J i / pool 1 J - 1 / 10000 := by
    have hh := hp i hi
    change 0 < max (J i / pool 1 J - 1 / 10000) 0 at hh
    by_contra hn
    rw [max_eq_right (le_of_lt (lt_of_not_ge hn))] at hh
    linarith
  have he : data.poolE.eval (Sum.elim s (Sum.elim u q)) = pool 1 J := by
    simp only [RationalMind.poolE,RExpr.eval,RExpr.eval_sumL,data.eval_transformedE admissible]
    rw [RationalMind.listSum_finRange]
    have hσ : (data.σ : ℝ)=1 := by norm_num [data,FiveContent.data]
    rw [hσ]
    rfl
  simp only [contrastE,RExpr.eval,RExpr.eval_sub,data.eval_transformedE admissible,he]
  change (J 0-J 1) * (pool 1 J)⁻¹ =
    max (J 0 / pool 1 J - 1 / 10000) 0 - max (J 1 / pool 1 J - 1 / 10000) 0
  rw [max_eq_left (hbranch 0 (Or.inl rfl)),max_eq_left (hbranch 1 (Or.inr rfl))]
  ring

theorem contrast_checked_bounds {box : RationalMind.Var 5 2 Unit Unit → ℚ × ℚ}
    {s : MindState (Fin 5) 2 Unit Unit} {u q : Fin 5 → ℝ} {a b : ℚ}
    (hc : contrastCheck box a b)
    (hm : RExpr.InBox box (Sum.elim s (Sum.elim u q)))
    (hp : ∀ i : Fin 5, (i=0 ∨ i=1) →
      0 < normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) i) :
    (a : ℝ) ≤ normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) 0 -
      normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) 1 ∧
    normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) 0 -
      normalizedTarget 1 (1 / 10000) (assembledInputs mind.drift u q s) 1 ≤ (b : ℝ) := by
  have he := (RExpr.bound_sound box contrastE hc.1).1 _ hm
  rw [contrast_eval s u q hp] at he
  have hl : (a : ℝ) ≤ ((RExpr.bound box contrastE).lo : ℝ) := Rat.cast_le.mpr hc.2.1
  have hh : ((RExpr.bound box contrastE).hi : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr hc.2.2
  exact ⟨hl.trans he.1,he.2.trans hh⟩

end
end MindFormal.A617Judgment.Sequential

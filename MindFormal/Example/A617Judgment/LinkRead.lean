import MindFormal.Example.A617Judgment.LinkParameters
import MindFormal.Run.A617Judgment.ActivityRanges
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.LinkStrength
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

theorem target_mem {z strong : Bool} {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (1001 / 100) (1 / 100) s)
    (hW : ∀ i j, |mindRelation s i j - (links z strong i j : ℝ)| ≤ 1 / 1000000)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 1 / 1000000)
    (hx : 299 / 1000 ≤ mindActivity s 2)
    (u q : Fin 4 → ℝ)
    (hu : ∀ i, (input z i : ℝ) ≤ u i ∧ u i ≤ (input z i : ℝ) + ReadWitness.slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    RExpr.InBox (targetBox z strong) (Sum.elim s (Sum.elim u q)) := by
  intro c
  rcases c with (ij | (i | (iba | il))) | (i | i)
  · obtain ⟨i,j⟩ := ij
    have hh := abs_le.mp (hW i j)
    norm_num [targetBox,mindRelation]
    change -(1 / 1000000 : ℝ) ≤ s (.inl (i,j)) - (links z strong i j : ℝ) ∧
      s (.inl (i,j)) - (links z strong i j : ℝ) ≤ 1 / 1000000 at hh
    constructor <;> linarith [hh.1,hh.2]
  · dsimp only [targetBox,Sum.elim_inl]
    by_cases hi : i = 2
    · subst i
      norm_num only [ite_true,Rat.cast_div,Rat.cast_ofNat]
      exact ⟨hx,(hs.1 2).2⟩
    · simp only [hi,ite_false,Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat]
      exact hs.1 i
  · obtain ⟨i,b,a⟩ := iba
    cases a
    simpa [targetBox,mindValue,neg_div] using abs_le.mp (hv i b)
  · exact coefficient_mem hs u q hu hq (.inl (.inr (.inr (.inr il))))
  · exact coefficient_mem hs u q hu hq (.inr (.inl i))
  · exact coefficient_mem hs u q hu hq (.inr (.inr i))

theorem target_bounds {z strong : Bool} {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (1001 / 100) (1 / 100) s)
    (hW : ∀ i j, |mindRelation s i j - (links z strong i j : ℝ)| ≤ 1 / 1000000)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 1 / 1000000)
    (hx : 299 / 1000 ≤ mindActivity s 2)
    (u q : Fin 4 → ℝ)
    (hu : ∀ i, (input z i : ℝ) ≤ u i ∧ u i ≤ (input z i : ℝ) + ReadWitness.slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    (low strong : ℝ) ≤ normalizedTarget 1 (1 / 100)
      (assembledInputs (mind z strong).drift u q s) (winner z strong) ∧
    normalizedTarget 1 (1 / 100)
      (assembledInputs (mind z strong).drift u q s) (loser z strong) ≤ (high strong : ℝ) := by
  have hmem := target_mem hs hW hv hx u q hu hq
  have hc := targets_checked z strong
  have he₀ := (RExpr.bound_sound (targetBox z strong)
    ((data z strong).targetE (winner z strong)) hc.1.1).1 _ hmem
  have he₁ := (RExpr.bound_sound (targetBox z strong)
    ((data z strong).targetE (loser z strong)) hc.2.1).1 _ hmem
  rw [(data z strong).eval_targetE (data_admissible z strong)] at he₀ he₁
  have hσ : ((data z strong).drift (data_admissible z strong)).activity.σ = 1 := by
    norm_num [RationalMind.drift,EquationInstance.drift,
      RationalMind.toInstance,data,ReadWitness.data]
  have hg : ((data z strong).drift (data_admissible z strong)).activity.g =
      (1 / 100 : ℝ) := by
    norm_num [RationalMind.drift,EquationInstance.drift,
      RationalMind.toInstance,data,ReadWitness.data]
  rw [hσ,hg] at he₀ he₁
  have hl : (low strong : ℝ) ≤ ((RExpr.bound (targetBox z strong)
    ((data z strong).targetE (winner z strong))).lo : ℝ) := Rat.cast_le.mpr hc.1.2
  have hh : ((RExpr.bound (targetBox z strong)
    ((data z strong).targetE (loser z strong))).hi : ℝ) ≤ (high strong : ℝ) :=
    Rat.cast_le.mpr hc.2.2
  exact ⟨hl.trans he₀.1,he₁.2.trans hh⟩

end
end MindFormal.A617Judgment.LinkStrength

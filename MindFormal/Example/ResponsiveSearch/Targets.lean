import MindFormal.Example.ResponsiveSearch.Coefficients

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The full changing pool in SR15. Bounds are simultaneous in the complete
state and every binary focus mode, so they may be applied along native IV. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set
open scoped BigOperators

/-- Exact transformed input with the entire self-including prediction row. -/
theorem input_eq (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (u q : Fin 3 → ℝ) (i : Fin 3) :
    assembledInputs (mind χ a).drift u q s i =
      max (drive (u i) (q i) (mindValue s i)+mindTrace s i ()/100+
        ∑ j, mindRelation s i j*mindActivity s j) 0 := by
  simp [assembledInputs,rawInput,mind,EquationInstance.drift,RationalMind.toInstance,
    positivePartTransform,oneContentDriftData,data]
  congr 1
  ring

/-- SR16 raw-input enclosure, simultaneously for all competitors. -/
theorem input_bounds (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 1/100)
    (u q : Fin 3 → ℝ) (hu : u ∈ inputRange)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i : Fin 3) :
    max (u i-3/100) 0 ≤ assembledInputs (mind χ a).drift u q s i ∧
      assembledInputs (mind χ a).drift u q s i ≤ (102/100)*u i+6/100 := by
  rw [input_eq]
  have hd := drive_bounds (hu.1 i).1 (hq i) (mindValue s i)
  have hp := abs_le.mp (prediction_bound s hx hW i)
  constructor
  · exact max_le_max (by linarith [(hr i).1]) le_rfl
  · apply max_le <;> linarith [(hr i).2,(hu.1 i).1]

/-- The denominator retains all three contents and the positive floor. -/
theorem pool_bounds (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 1/100)
    (u q : Fin 3 → ℝ) (hu : u ∈ inputRange)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    1 ≤ pool 1 (assembledInputs (mind χ a).drift u q s) ∧
      pool 1 (assembledInputs (mind χ a).drift u q s) ≤ 628/100 := by
  have hb := input_bounds χ a s hx hr hW u q hu hq
  have hl (i) : 0 ≤ assembledInputs (mind χ a).drift u q s i :=
    (le_max_right _ _).trans (hb i).1
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hl i)
  · have he := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hb i).2
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    have hh := hu.2.2
    dsimp [pool]
    linarith

/-- With zero useful input the useful activity target is at most .01. -/
theorem zero_target (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 1/100)
    (u q : Fin 3 → ℝ) (hu : u ∈ inputRange)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i : Fin 3) (hui : u i = 0) :
    normalizedTarget 1 (1/20) (assembledInputs (mind χ a).drift u q s) i ≤ 1/100 := by
  have hb := (input_bounds χ a s hx hr hW u q hu hq i).2
  rw [hui] at hb
  have hp := (pool_bounds χ a s hx hr hW u q hu hq).1
  apply max_le _ (by norm_num)
  have hdiv : assembledInputs (mind χ a).drift u q s i /
      pool 1 (assembledInputs (mind χ a).drift u q s) ≤ 6/100 :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  linarith

/-- A useful four-unit return supplies the source's strict positive target margin. -/
theorem useful_target (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 1/100)
    (u q : Fin 3 → ℝ) (hu : u ∈ inputRange)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i : Fin 3) (hui : u i = 4) :
    457/785 ≤ normalizedTarget 1 (1/20) (assembledInputs (mind χ a).drift u q s) i := by
  have hb := (input_bounds χ a s hx hr hW u q hu hq i).1
  rw [hui] at hb
  norm_num at hb
  have hp := pool_bounds χ a s hx hr hW u q hu hq
  have hdiv : 397/628 ≤ assembledInputs (mind χ a).drift u q s i /
      pool 1 (assembledInputs (mind χ a).drift u q s) :=
    (le_div_iff₀ (by linarith [hp.1])).mpr (by nlinarith [hp.2])
  exact (show (457/785:ℝ) ≤ _-1/20 by linarith).trans (le_max_left _ _)

/-- The cue's compulsory contribution gives the upper useful target used for loss. -/
theorem useful_target_upper (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 1/100)
    (u q : Fin 3 → ℝ) (hu : u ∈ inputRange)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    normalizedTarget 1 (1/20) (assembledInputs (mind χ a).drift u q s) 0 ≤ 628/1000 := by
  let J := assembledInputs (mind χ a).drift u q s
  have hb := input_bounds χ a s hx hr hW u q hu hq
  have h0 : J 0 ≤ 414/100 := by have := (hb 0).2; dsimp [J]; linarith [(hu.1 0).2]
  have h1 : 97/100 ≤ J 1 := by
    have := (hb 1).1
    rw [hu.2.1] at this
    norm_num at this
    exact this
  have h2 : 0 ≤ J 2 := (le_max_right _ _).trans (hb 2).1
  have hp : 0 < pool 1 J := by
    have := (pool_bounds χ a s hx hr hW u q hu hq).1
    linarith
  have hdiv : J 0 / pool 1 J ≤ 678/1000 := by
    apply (div_le_iff₀ hp).mpr
    dsimp [pool]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero,add_zero]
    change J 0 ≤ 678/1000 * (1+(J 0+(J 1+J 2)))
    nlinarith
  exact max_le (by linarith) (by norm_num)

end
end MindFormal.ResponsiveSearch

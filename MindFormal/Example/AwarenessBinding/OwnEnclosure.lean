import MindFormal.Example.AwarenessBinding.WriterBounds
set_option linter.style.header false

namespace MindFormal.AwarenessBinding
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Exactly three nonzero source rows are priced; the D4 row is free. -/
def noiseBound (c : Coord) : ℝ := match c with
  | .inr (.inr (.inr _)) => 0
  | _ => 5 * epsilon^2 / 4

theorem rowSquare_bound (z : InstanceArguments 1 1 Unit Unit) (c : Coord) :
    ∑ j, (mind.amplitude z c j)^2 ≤ noiseBound c^2 := by
  rcases c with c | (c | (c | c))
  all_goals simp only [mind, loading, noiseBound, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, le_refl]
  all_goals exact pow_le_pow_left₀ (row_pos _).le (row_bounds _).2.le 2

variable {Ω : Type*} [MeasurableSpace Ω]

def box (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    OwnBox (experiment G hG) 1 where
  starts := {zeroStart}
  inputs := returnEnvelope
  X := 1
  Xr := 1
  ρW := 10 * epsilon
  ρv := 10 * epsilon
  KW := 4 * epsilon
  Kv := 3 * epsilon
  ϖx := epsilon
  ϖW := epsilon
  ϖv := epsilon
  lam := 1
  allowance := fun _ ↦ epsilon
  loading := noiseBound
  allowance_pos := fun _ ↦ epsilon_pos
  allowance_x := fun _ ↦ le_rfl
  allowance_W := fun _ _ ↦ le_rfl
  allowance_v := fun _ _ _ ↦ le_rfl
  trace_cap := le_rfl
  trace_start := by intro s hs; rcases hs with rfl; intro i l; norm_num [zeroStart, mindTrace]
  rate_cap := by
    intro l
    norm_num [experiment, mind, data, EquationInstance.drift, RationalMind.toInstance]
  KW_nonneg := mul_nonneg (by norm_num) epsilon_pos.le
  Kv_nonneg := mul_nonneg (by norm_num) epsilon_pos.le
  relation_cap := by
    intro s0 hs0 s hb u q _ hu hq i j
    rcases hs0 with rfl
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j
    exact relation_cap s hb u q hu hq
  value_cap := by
    intro s0 hs0 s hb u q _ hu _ i b t
    rcases hs0 with rfl
    have hi : i = 0 := Subsingleton.elim _ _
    have hb0 : b = 0 := Subsingleton.elim _ _
    have ht : t = () := Subsingleton.elim _ _
    subst i; subst b; subst t
    exact value_cap s hb u q hu
  loading_cap := by intros s0 hs0 s hs hb u q hu hue hq c; exact rowSquare_bound (s,u,q) c
  close_W := by norm_num [epsilon]
  close_v := by norm_num [epsilon]
  close_x := by
    intro s0 hs0 i
    rcases hs0 with rfl
    norm_num [zeroStart, mindActivity, experiment, mind, data, RationalMind.toInstance,
      EquationInstance.drift, epsilon]
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by let := G.probability; simp [experiment]
  start_mem := by intro ω _; exact Set.mem_singleton _
  world_mem := by
    intro ω _ h _ t _
    change inputRead (actionPast t h) 0 = 1 ∨ inputRead (actionPast t h) 0 = 2
    unfold inputRead
    split_ifs <;> simp

/-- The original own-run closes its componentwise artificial box; no
successful run or frozen-writer reference is a premise. -/
theorem box_event (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (box G hG).errorProbability ≤ G.μ.real good ∧
      ∀ ω ∈ good, (experiment G hG).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0:ℝ) 1,
          InCorridorBox 0 1 1 (10*epsilon) (10*epsilon)
            (((experiment G hG).supportHistory ω).state t) ∧
          ∀ c, |((experiment G hG).supportHistory ω).driver t.toNNReal c| < epsilon := by
  obtain ⟨good, hm, _, hp, hg⟩ := (box G hG).event (by rfl)
  exact ⟨good, hm, hp, hg⟩


/-- The trace has zero price; the three original nontrace rows share one bill. -/
theorem errorProbability_le (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (box G hG).errorProbability ≤ 6 * Real.exp (-8 / (25 * epsilon^2)) := by
  unfold OwnBox.errorProbability
  apply (min_le_right _ _).trans
  norm_num [box, noiseBound, Finset.sum_filter, Fintype.sum_sum_type,
    Fin.sum_univ_one, epsilon]
  ring_nf
  exact le_rfl

theorem success_pos : 0 < 1 - 6 * Real.exp (-8 / (25 * epsilon^2)) := by
  have he := Real.add_one_le_exp (8 / (25 * epsilon^2))
  have hp := Real.exp_pos (8 / (25 * epsilon^2))
  rw [neg_div, Real.exp_neg]
  have hbig : (6:ℝ) < Real.exp (8 / (25 * epsilon^2)) := by
    norm_num [epsilon] at he ⊢
    linarith
  have hb := (div_lt_one hp).mpr hbig
  simpa only [div_eq_mul_inv] using sub_pos.mpr hb

/-- An unconditional event of the printed positive mass controls all four
state coordinates and all original innovations through the entire horizon. -/
theorem positive_box_event (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 6 * Real.exp (-8 / (25 * epsilon^2)) ≤ G.μ.real good ∧
      ∀ ω ∈ good, (experiment G hG).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0:ℝ) 1,
          InCorridorBox 0 1 1 (10*epsilon) (10*epsilon)
            (((experiment G hG).supportHistory ω).state t) ∧
          ∀ c, |((experiment G hG).supportHistory ω).driver t.toNNReal c| < epsilon := by
  obtain ⟨good, hm, hp, hg⟩ := box_event G hG
  exact ⟨good, hm, (sub_le_sub_left (errorProbability_le G hG) 1).trans hp, hg⟩

end
end MindFormal.AwarenessBinding

import MindFormal.Example.ChoicePreparations.CycleCoefficients

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- Coordinate budgets in the single common short-time box. -/
def allowance (c : Coord) : ℝ := match c with
  | .inl _ => 1/2000
  | .inr (.inl _) => 3/10000000
  | _ => 1/1000

theorem allowance_lower (c : Coord) : 3/10000000 ≤ allowance c := by
  rcases c with c | (c | (c | c)) <;> norm_num [allowance]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The existing OwnBox, with every field proved from the common mind.
No event or actual-state enclosure is supplied as a hypothesis. -/
def box (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3) :
    OwnBox (experiment G hG m) (3/10) where
  starts := {start}
  inputs := {input m}
  X := 901/1000
  Xr := 901/1000
  ρW := 1/50
  ρv := 3/2000
  KW := 1/20
  Kv := 1/1000000
  ϖx := 3/10000000
  ϖW := 1/2000
  ϖv := 1/1000
  lam := 10
  allowance := allowance
  loading := fun _ ↦ epsilon
  allowance_pos := fun c ↦ lt_of_lt_of_le (by norm_num) (allowance_lower c)
  allowance_x := fun _ ↦ le_rfl
  allowance_W := fun _ _ ↦ le_rfl
  allowance_v := fun _ _ _ ↦ le_rfl
  trace_cap := le_rfl
  trace_start := by
    rintro s0 rfl i l
    cases l
    rw [start_arrays.2.1]
    norm_num
  rate_cap := fun _ ↦ le_rfl
  KW_nonneg := by norm_num
  Kv_nonneg := by norm_num
  relation_cap := by
    rintro s0 rfl s hs u q hu rfl hq i j
    exact relation_cap hs (input m) q hu
      (fun i ↦ (le_abs_self _).trans
        ((norm_le_pi_norm (input m) i).trans (input_bounds m).2)) hq i j
  value_cap := by
    rintro s0 rfl s hs u q _ rfl _ i b τ
    cases τ
    exact value_cap hs m q i b
  loading_cap := by
    intro _ _ _ _ _ _ _ _ _ _ c
    change (∑ j, (epsilon * (data.loading c j : ℝ))^2) ≤ epsilon^2
    rcases c with c | (c | (c | c)) <;> simp [data, apply_ite, ite_pow, sq_nonneg]
  close_W := by norm_num
  close_v := by norm_num
  close_x := by
    rintro s0 rfl i
    rw [start_arrays.1]
    norm_num [experiment, mind, EquationInstance.drift, data, RationalMind.toInstance]
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by
    let := G.probability
    change 1-0 ≤ G.μ.real univ
    simp
  start_mem := fun _ _ ↦ rfl
  world_mem := fun _ _ _ _ _ _ ↦ rfl

/-- Even charging the six zero-noise trace rows, the common bill is
smaller than the source's 5.4·10⁻⁷. -/
theorem failure_le (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3) :
    (box G hG m).errorProbability ≤ 54/100000000 := by
  have hexp : (7:ℝ)^10 ≤ Real.exp 60 := by
    calc
      _ ≤ (Real.exp 6)^10 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (6:ℝ)]) 10
      _ = Real.exp 60 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp (-60) ≤ 1/(7:ℝ)^10 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp
  have hterm (c : Coord) :
      2 * Real.exp (-(allowance c ^ 2 / (2 * epsilon^2 * (3/10)))) ≤ 2/(7:ℝ)^10 := by
    have ha := allowance_lower c
    have hsq : (3/10000000:ℝ)^2 ≤ allowance c^2 := by nlinarith
    have hd : (60:ℝ) ≤ allowance c^2 / (2*epsilon^2*(3/10)) := by
      norm_num [epsilon, le_div_iff₀] at *
      nlinarith
    have hm := Real.exp_le_exp.mpr (neg_le_neg hd)
    nlinarith
  apply (min_le_right _ _).trans
  change 0 + (∑ c ∈ Finset.univ.filter (fun _ : Coord ↦ epsilon ≠ 0),
    2 * Real.exp (-(allowance c ^ 2 / (2 * epsilon^2 * (3/10))))) ≤ _
  simp only [epsilon_pos.ne', ne_eq, not_false_eq_true, Finset.filter_true, zero_add]
  calc
    _ ≤ ∑ _c : Coord, 2/(7:ℝ)^10 := Finset.sum_le_sum fun c _ ↦ hterm c
    _ ≤ _ := by norm_num [Coord, CoordinateIndex]

/-- One event controls every activity, trace, relation and value in each
of the three native menu experiments, with the advertised probability. -/
theorem box_event (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-54/100000000 ≤ G.μ.real good ∧
      ∀ z ∈ good, (experiment G hG m).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t) ∧
          ∀ c, |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c := by
  obtain ⟨good, hgm, _, hmass, hg⟩ := (box G hG m).event (by rfl)
  refine ⟨good, hgm, ?_, hg⟩
  have hf := failure_le G hG m
  change 1-(box G hG m).errorProbability ≤ G.μ.real good at hmass
  linarith

end
end MindFormal.ChoicePreparations.Cycle

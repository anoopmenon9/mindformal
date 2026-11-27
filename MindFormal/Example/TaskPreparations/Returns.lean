import MindFormal.Example.TaskPreparations.Tables
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.SupportHistory
set_option linter.style.header false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-! MT18.1's finite returned pulse, read from the original strict-past action
record. The latest occupied slot suffices on native refractory histories. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The original last occupied slot, with the empty-history case kept separate. -/
def lastSlot {N : ℕ} (h : FiniteActionHistory (Fin N)) : ActionSlot (Fin N) :=
  h.val (nextIndex h - 1)

theorem lastSlot_measurable {N : ℕ} : Measurable (lastSlot (N := N)) :=
  history_slot_measurable.comp
    (measurable_id.prodMk (nextIndex_measurable.sub measurable_const))

/-- The half-pause return is present only strictly after the act and before
its stated expiration. No future record or physical state is read. -/
def pulseMark {N : ℕ} (duration t : ℝ) (h : FiniteActionHistory (Fin N)) : Fin N ⊕ Unit :=
  if nextIndex h ≠ 0 ∧ (lastSlot h).1 < t ∧ t < (lastSlot h).1 + duration
    then (lastSlot h).2 else Sum.inr ()

theorem pulseMark_measurable {N : ℕ} (duration : ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦ pulseMark duration p.1 p.2) := by
  have hl : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦ lastSlot p.2) :=
    lastSlot_measurable.comp measurable_snd
  apply Measurable.ite _ hl.snd measurable_const
  exact (measurableSet_eq_fun (nextIndex_measurable.comp measurable_snd)
    (measurable_const (a := 0))).compl.inter
      ((measurableSet_lt hl.fst measurable_fst).inter
        (measurableSet_lt measurable_fst (hl.fst.add_const duration)))

/-- Extra sensed input in the two primary ports. `code` is the predeclared
output rank 1+j/|C_out|; other ports never receive this return. -/
def bonus (core : ℕ) (code : Fin (core + 2) → ℝ)
    (mark : Fin (core + 2) ⊕ Unit) (i : Fin (core + 2)) : ℝ :=
  match mark with
  | .inr _ => 0
  | .inl j => if i = plus core then tiny^2 * code j else
      if i = minus core then tiny^2 * (3 - code j) else 0

theorem bonus_bounds (core : ℕ) (code : Fin (core + 2) → ℝ)
    (hc : ∀ j, 1 ≤ code j ∧ code j ≤ 2)
    (mark : Fin (core + 2) ⊕ Unit) (i : Fin (core + 2)) :
    0 ≤ bonus core code mark i ∧ bonus core code mark i ≤ 2 * tiny^2 := by
  cases mark with
  | inr _ => simp [bonus, sq_nonneg]
  | inl j =>
    unfold bonus
    split_ifs
    · exact ⟨mul_nonneg (sq_nonneg tiny) (by linarith [(hc j).1]),
        by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hc j).2 (sq_nonneg tiny)⟩
    · exact ⟨mul_nonneg (sq_nonneg tiny) (by linarith [(hc j).2]),
        by nlinarith [mul_le_mul_of_nonneg_left (show 3 - code j ≤ 2 by
          linarith [(hc j).1]) (sq_nonneg tiny)]⟩
    · exact ⟨le_rfl, by positivity⟩

/-- The finite return read before restriction to the strict past. -/
def returned (core : ℕ) (U : Fin (core + 2) → ℝ) (duration : ℝ)
    (code : Fin (core + 2) → ℝ) (t : ℝ)
    (h : FiniteActionHistory (Fin (core + 2))) (i : Fin (core + 2)) : ℝ :=
  U i + bonus core code (pulseMark duration t h) i

theorem returned_measurable (core : ℕ) (U : Fin (core + 2) → ℝ) (duration : ℝ)
    (code : Fin (core + 2) → ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin (core + 2)) ↦
      returned core U duration code p.1 (actionPast p.1 p.2)) := by
  apply Measurable.of_eval
  intro i
  apply measurable_const.add
  exact (measurable_of_finite (fun mark ↦ bonus core code mark i)).comp
    ((pulseMark_measurable duration).comp (measurable_fst.prodMk actionPast_measurable))

theorem returned_bound (core : ℕ) (U : Fin (core + 2) → ℝ) (hU : 0 ≤ U)
    (duration : ℝ) (code : Fin (core + 2) → ℝ)
    (hc : ∀ j, 1 ≤ code j ∧ code j ≤ 2)
    (t : ℝ) (h : FiniteActionHistory (Fin (core + 2))) :
    ‖returned core U duration code t h‖ ≤ ‖U‖ + 2*tiny^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |U i + bonus core code (pulseMark duration t h) i| ≤ _
  rw [abs_of_nonneg (add_nonneg (hU i) (bonus_bounds core code hc _ i).1)]
  exact add_le_add (le_abs_self (U i) |>.trans (norm_le_pi_norm U i))
    (bonus_bounds core code hc _ i).2

attribute [local irreducible] actionPast
set_option backward.isDefEq.respectTransparency true

/-- MT18.1's bounded causal stream over the existing world type. Every
chronological history is admitted, including histories outside the native event. -/
theorem returned_causal {core : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω (Coord (core + 2)))
    (U : Fin (core + 2) → ℝ) (hU : 0 ≤ U) (duration : ℝ)
    (code : Fin (core + 2) → ℝ) (hc : ∀ j, 1 ≤ code j ∧ code j ≤ 2) :
    CausalWorldHyp G.μ G.filtration (fun t h (_ : Ω) ↦ returned core U duration code t h) where
  joint := by
    change Measurable (fun p : (ℝ≥0 × {h : FiniteActionHistory (Fin (core + 2)) //
      ChronologicalHistory h}) × Ω ↦
      returned core U duration code p.1.1 (actionPast p.1.1 p.1.2.val))
    have hp : Measurable (fun p : (ℝ≥0 ×
        {h : FiniteActionHistory (Fin (core + 2)) // ChronologicalHistory h}) × Ω ↦
        ((p.1.1 : ℝ), p.1.2.val)) := by fun_prop
    convert (returned_measurable core U duration code).comp hp using 1
    rfl
  history_progressive := fun H ↦ by
    let : MeasurableSpace Ω := G.filtration H
    change Measurable (fun p :
      (Iic H × {h : FiniteActionHistory (Fin (core + 2)) // ChronologicalHistory h}) × Ω ↦
      returned core U duration code (p.1.1 : ℝ≥0) (actionPast (p.1.1 : ℝ≥0) p.1.2.val))
    have hp : Measurable (fun p :
      (Iic H × {h : FiniteActionHistory (Fin (core + 2)) // ChronologicalHistory h}) × Ω ↦
      (((p.1.1 : ℝ≥0) : ℝ), p.1.2.val)) :=
      (measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd)
    convert (returned_measurable core U duration code).comp hp using 1
    rfl
  common_bound := by
    apply Filter.Eventually.of_forall
    intro ω h hh R hR
    refine ⟨‖U‖ + 2*tiny^2, by positivity, ?_⟩
    intro t ht
    change ‖returned core U duration code t (actionPast t h)‖ ≤ _
    exact returned_bound core U hU duration code hc t (actionPast t h)

def world {core : ℕ} (I : EquationInstance (core + 2) 2 Unit Unit (Coord (core + 2)))
    (hsensed : I.sensed = Finset.univ)
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω (Coord (core + 2)))
    (U : Fin (core + 2) → ℝ) (hU : 0 ≤ U) (duration : ℝ)
    (code : Fin (core + 2) → ℝ) (hc : ∀ j, 1 ≤ code j ∧ code j ≤ 2) :
    ConstructedWorld I G where
  world := fun t h _ ↦ returned core U duration code t h
  causal := returned_causal G U hU duration code hc
  nonnegative := fun _ h _ t _ i ↦
    add_nonneg (hU i) (bonus_bounds core code hc _ i).1
  off_sensed := fun _ _ _ _ _ i hi ↦
    False.elim (hi (by rw [hsensed]; exact Finset.mem_univ i))

/-- MT18.1's half-pause pulse is strictly positive in both delivered kinds
for each declared output code. The input pulse has size epsilon squared. -/
theorem pulse_positive (core : ℕ) (code : Fin (core + 2) → ℝ)
    (hc : ∀ j, 1 ≤ code j ∧ code j ≤ 2) (j : Fin (core + 2)) :
    0 < bonus core code (.inl j) (plus core) ∧
    0 < bonus core code (.inl j) (minus core) := by
  have hne : minus core ≠ plus core := by
    intro h
    have := congrArg Fin.val h
    simp [minus, plus] at this
  simp only [bonus, ite_eq_right hne, ↓reduceIte]
  constructor <;> apply mul_pos (sq_pos_of_pos tiny_pos) <;> linarith [(hc j).1,(hc j).2]

end
end MindFormal.TaskPreparations

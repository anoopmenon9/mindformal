import MindFormal.Example.UnconfinedLearning.World
import MindFormal.Run.HomogeneousKernel
set_option linter.style.header false

/-! F5's ST7 received stream, shared by the settling and escape arms.
The inputs are the original member instances, their Brownian ground and
entering bits. The output is a constructed homogeneous world: every native
act toggles its sender's bit, and each receiver reads ST7's bounded sum.
`HomogeneousGroupWorld.program` then supplies jointly measurable residual
segments retaining all physical arrays, unfinished pulses and both releases.
Its cut/restart theorems apply because the memory composition law is proved
here. No event, transition, invariant measure or replay history is supplied.
-/
namespace MindFormal.A595Continuing
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A]

def bitValue (b : Bool) : ℝ := if b then 1 else 0

theorem bitValue_bounds (b : Bool) : 0 ≤ bitValue b ∧ bitValue b ≤ 1 := by
  cases b <;> norm_num [bitValue]

def advanceBits (m : A → Bool) (h : A → FiniteActionHistory (Fin 1)) : A → Bool :=
  fun a ↦ m a ^^ decide (nextIndex (h a) % 2 = 1)

omit [Fintype A] in
theorem advanceBits_measurable : Measurable
    (fun p : (A → Bool) × (A → FiniteActionHistory (Fin 1)) ↦ advanceBits p.1 p.2) := by
  apply Measurable.of_eval
  intro a
  have hm : Measurable (fun p : (A → Bool) × (A → FiniteActionHistory (Fin 1)) ↦
      p.1 a) := (measurable_pi_apply a).comp measurable_fst
  have hh : Measurable (fun p : (A → Bool) × (A → FiniteActionHistory (Fin 1)) ↦
      nextIndex (p.2 a)) := nextIndex_measurable.comp
    ((measurable_pi_apply a).comp measurable_snd)
  exact (measurable_of_countable (fun p : Bool × ℕ ↦ p.1 ^^ decide (p.2 % 2 = 1))).comp
    (hm.prodMk hh)

omit [Fintype A] in
theorem advanceBits_empty (m : A → Bool) :
    advanceBits m (fun _ ↦ emptyHistory (Fin 1)) = m := by
  have hn : nextIndex (emptyHistory (Fin 1)) = 0 := (Nat.find_eq_zero _).mpr rfl
  funext a
  simp [advanceBits, hn]

omit [Fintype A] in
theorem advanceBits_join (m : A → Bool) (c : ℝ)
    (past future : A → FiniteActionHistory (Fin 1)) :
    advanceBits m (fun a ↦ joinHistory c (past a) (future a)) =
      advanceBits (advanceBits m past) future := by
  funext a
  simp only [advanceBits, nextIndex_joinHistory, UnconfinedLearning.parity_add,
    Bool.xor_assoc]

/-- The exact finite-population ST7 read, including the singleton case. -/
def received (m : A → Bool) (a : A) : ℝ :=
  1 + bitValue (m a) + (∑ b ∈ Finset.univ.erase a, bitValue (m b)) /
    (2 * (max 1 (Fintype.card A - 1) : ℕ))

theorem received_measurable (a : A) : Measurable (fun m : A → Bool ↦ received m a) := by
  unfold received
  fun_prop

theorem received_bounds (m : A → Bool) (a : A) : 1 ≤ received m a ∧ received m a ≤ 5/2 := by
  have hd : (0 : ℝ) < (max 1 (Fintype.card A - 1) : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) (le_max_left _ _))
  have hs0 : 0 ≤ ∑ b ∈ Finset.univ.erase a, bitValue (m b) :=
    Finset.sum_nonneg fun b _ ↦ (bitValue_bounds (m b)).1
  have hs : (∑ b ∈ Finset.univ.erase a, bitValue (m b)) ≤
      (max 1 (Fintype.card A - 1) : ℕ) := by
    calc
      _ ≤ ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) :=
        Finset.sum_le_sum fun b _ ↦ (bitValue_bounds (m b)).2
      _ = (Fintype.card A - 1 : ℕ) := by simp
      _ ≤ (max 1 (Fintype.card A - 1) : ℕ) := by exact_mod_cast le_max_right 1 _
  have hf : (∑ b ∈ Finset.univ.erase a, bitValue (m b)) /
      (2 * (max 1 (Fintype.card A - 1) : ℕ)) ≤ (1/2 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  unfold received
  constructor
  · have := div_nonneg hs0 (by positivity : (0 : ℝ) ≤
        2 * (max 1 (Fintype.card A - 1) : ℕ))
    linarith [(bitValue_bounds (m a)).1]
  · linarith [(bitValue_bounds (m a)).2]

theorem received_singleton (m : Unit → Bool) : received m () = 1 + bitValue (m ()) := by
  simp [received]

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

omit [Fintype J] in
/-- No private innovation is needed by the deterministic bit world. The
empty source extension preserves the original ground and its whole past. -/
theorem sourceLaw_empty (G : EquationGround Ω J) :
    BrownianFiltration G.μ G.filtration (Sum.elim G.brownian (fun e : Empty ↦ nomatch e)) := by
  let e : J ⊕ Empty ≃ J := Equiv.sumEmpty J Empty
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; cases j with
    | inl j => exact G.isBrownian j
    | inr j => exact j.elim
  · intro j; cases j with
    | inl j => exact G.adapted j
    | inr j => exact j.elim
  · convert G.joint_independent.precomp e.injective using 1
    funext j ω t
    cases j with
    | inl j => rfl
    | inr j => exact j.elim
  · intro s
    let f : (J × ℝ≥0 → ℝ) → ((J ⊕ Empty) × ℝ≥0 → ℝ) :=
      fun w p ↦ w (e p.1, p.2)
    have hf : Measurable f := Measurable.of_eval fun p ↦ measurable_pi_apply _
    have he : (fun ω ↦ fun p : (J ⊕ Empty) × ℝ≥0 ↦
        Sum.elim G.brownian (fun x : Empty ↦ nomatch x) p.1 (s+p.2) ω -
          Sum.elim G.brownian (fun x : Empty ↦ nomatch x) p.1 s ω) =
        f ∘ (fun ω ↦ fun p : J × ℝ≥0 ↦ G.brownian p.1 (s+p.2) ω - G.brownian p.1 s ω) := by
      funext ω p
      rcases p with ⟨j,t⟩
      cases j with
      | inl j => rfl
      | inr j => exact j.elim
    rw [he, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_right (G.future_independent s)
      (MeasurableSpace.comap_mono hf.comap_le)

variable [Nonempty A] {n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

set_option maxHeartbeats 800000 in
-- The dependent world fields elaborate the physical-array and record spaces together.
def bitWorld (I : (a : A) → EquationInstance 1 (n a) (T a) (Λ a) J)
    (hs : ∀ a, (I a).sensed = Finset.univ) (G : EquationGround Ω J) (initial : A → Bool) :
    GroupEquationWorld I G where
  Memory := A → Bool
  memorySpace := inferInstance
  Private := Empty
  privateFinite := inferInstance
  privateSource := fun e ↦ nomatch e
  sourceLaw := sourceLaw_empty G
  initial := fun _ ↦ initial
  initial_measurable := measurable_const
  emit := fun _ h m _ a _ ↦ received (advanceBits m h) a
  emit_joint := by
    intro a
    change Measurable (fun p :
      (((A → Bool) × (J ⊕ Empty → C(ℝ≥0, ℝ))) ×
        FiniteClocks.Histories A (fun _ ↦ 1)) × ℝ≥0 ↦
      fun _ : Fin 1 ↦ received
        (advanceBits p.1.1.1 (fun b ↦ actionPast p.2 (p.1.2 b).val)) a)
    apply Measurable.of_eval
    intro i
    apply (received_measurable a).comp
    apply advanceBits_measurable.comp (f := fun p :
      (((A → Bool) × (J ⊕ Empty → C(ℝ≥0, ℝ))) ×
        FiniteClocks.Histories A (fun _ ↦ 1)) × ℝ≥0 ↦
      (p.1.1.1, fun b ↦ actionPast p.2 (p.1.2 b).val))
    refine measurable_fst.fst.fst.prodMk (Measurable.of_eval fun b ↦ ?_)
    exact actionPast_measurable.comp
      ((measurable_coe_nnreal_real.comp measurable_snd).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply b).comp measurable_fst.snd)))
  bound := by
    intro m w h a H
    refine ⟨5/2, by norm_num, fun t _ ↦ ?_⟩
    change ‖fun _ : Fin 1 ↦ received (advanceBits m (fun b ↦ actionPast t (h b).val)) a‖ ≤ _
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg (by
      linarith [(received_bounds (advanceBits m (fun b ↦ actionPast t (h b).val)) a).1])]
    exact (received_bounds _ a).2
  positive := by
    intro m w h a t i
    change 0 ≤ received (advanceBits m (fun b ↦ actionPast t (h b).val)) a
    linarith [(received_bounds (advanceBits m (fun b ↦ actionPast t (h b).val)) a).1]
  supported := by
    intro m w h a t i hi
    exact False.elim (hi (by rw [hs a]; exact Finset.mem_univ i))

/-- Native bit memory composes on the exact closed-prefix/future records.
All stochastic and homogeneous-world obligations are derived from ST7. -/
def homogeneousWorld (I : (a : A) → EquationInstance 1 (n a) (T a) (Λ a) J)
    (hs : ∀ a, (I a).sensed = Finset.univ) (G : EquationGround Ω J) (initial : A → Bool) :
    HomogeneousGroupWorld I G where
  world := bitWorld I hs G initial
  advance := fun m _ _ h ↦ advanceBits m h
  read := fun m a _ ↦ received m a
  advance_joint := by
    apply advanceBits_measurable.comp (f := fun p :
      (((A → Bool) × (J ⊕ Empty → C(ℝ≥0, ℝ))) ×
        FiniteClocks.Histories A (fun _ ↦ 1)) × ℝ≥0 ↦
      (p.1.1.1, fun a ↦ (p.1.2 a).val))
    exact measurable_fst.fst.fst.prodMk (Measurable.of_eval fun a ↦
      measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_fst.snd))
  zero := fun m _ _ ↦ advanceBits_empty m
  source_prefix := fun _ _ _ _ ↦ rfl
  emit_read := fun _ _ _ _ ↦ rfl
  compose := fun m _ c _ past future _ ↦ advanceBits_join m c past future

end
end MindFormal.A595Continuing

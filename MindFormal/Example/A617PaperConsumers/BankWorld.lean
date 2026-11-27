import MindFormal.Example.A617PaperConsumers.BankGaps
import MindFormal.Example.A617PaperConsumers.BankGlobal
import MindFormal.Run.ConditionalRoutes.World
import MindFormal.Run.GroupReplayClocks
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Occupants := Fin 6 → Finset (Fin 32)

def OccupantsAllowed (f : Occupants) : Prop :=
  ∀ c, 1 ≤ (f c).card ∧ (f c).card ≤ 2 ∧ ∀ i ∈ f c, 15 ≤ i.val ∧ i.val ≤ 18

def address (c : Fin 6) : Fin 32 := ⟨c.val, by omega⟩

def seen (h : FiniteActionHistory (Fin 32)) (c : Fin 6) : Prop :=
  ∃ k, (h.val k).2 = Sum.inl (address c)

theorem seen_measurable (c : Fin 6) : MeasurableSet {h | seen h c} := by
  unfold seen
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  exact (measurableSet_singleton (Sum.inl (address c))).preimage
    (((measurable_pi_apply k).comp measurable_subtype_coe).snd)

def returned (f : Occupants) (h : FiniteActionHistory (Fin 32)) (i : Fin 32) : Prop :=
  ∃ c : Fin 6, ConditionalRoutes.windowLabel ready 25 (address c) h ∧ i ∈ f c

theorem returned_measurable (f : Occupants) (i : Fin 32) :
    MeasurableSet {h | returned f h i} := by
  unfold returned
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro c
  by_cases hi : i ∈ f c
  · simpa only [hi, and_true] using ConditionalRoutes.windowLabel_measurable ready 25 (address c)
  · simp only [hi, and_false, ofPred_false]
    exact MeasurableSet.empty

def primaryParity (h : FiniteActionHistory (Fin 32)) : ℝ :=
  (RetainedClock.nextIndex h % 2 : ℕ)

theorem primaryParity_measurable : Measurable primaryParity :=
  (measurable_of_countable (fun n : ℕ ↦ ((n%2 : ℕ) : ℝ))).comp
    RetainedClock.nextIndex_measurable

def feedback (h : FiniteActionHistory (Fin 32)) (i : Fin 32) : ℝ :=
  if i = port 0 then ε * (1 / 4 + primaryParity h / 8)
  else if i = port 1 then ε * (1 / 2 - primaryParity h / 8)
  else if ∃ c : Fin 6, i.val = 24 + c.val ∧ seen h c then ε / 8 else 0

theorem feedback_bounds (h : FiniteActionHistory (Fin 32)) (i : Fin 32) :
    0 ≤ feedback h i ∧ feedback h i ≤ ε := by
  have hp : 0 ≤ primaryParity h ∧ primaryParity h ≤ 1 := by
    constructor
    · dsimp [primaryParity]; positivity
    · dsimp [primaryParity]
      exact_mod_cast (show RetainedClock.nextIndex h % 2 ≤ 1 by omega)
  have he := ε_pos
  unfold feedback
  split_ifs <;> constructor <;> nlinarith [mul_nonneg he.le hp.1,
    mul_le_mul_of_nonneg_left hp.2 he.le]

theorem feedback_measurable : Measurable feedback := by
  apply Measurable.of_eval
  intro i
  have hs : MeasurableSet {h : FiniteActionHistory (Fin 32) |
      ∃ c : Fin 6, i.val = 24 + c.val ∧ seen h c} := by
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro c
    by_cases hi : i.val = 24 + c.val
    · simpa only [hi, true_and] using seen_measurable c
    · simp only [hi, false_and, ofPred_false]; exact MeasurableSet.empty
  have h0 : Measurable fun h : FiniteActionHistory (Fin 32) ↦
      ε * (1 / 4 + primaryParity h / 8) :=
    measurable_const.mul (measurable_const.add (primaryParity_measurable.div_const 8))
  have h1 : Measurable fun h : FiniteActionHistory (Fin 32) ↦
      ε * (1 / 2 - primaryParity h / 8) :=
    measurable_const.mul (measurable_const.sub (primaryParity_measurable.div_const 8))
  unfold feedback
  by_cases hi0 : i = port 0
  · subst i
    simpa only [↓reduceIte] using h0
  · by_cases hi1 : i = port 1
    · subst i
      simpa only [show port 1 ≠ port 0 by decide, ↓reduceIte] using h1
    · simpa only [hi0, hi1, ↓reduceIte] using
        (Measurable.ite hs measurable_const measurable_const :
          Measurable fun h ↦ if ∃ c : Fin 6, i.val = 24 + c.val ∧ seen h c then ε / 8 else 0)

def received (reverse : Bool) (q : Fin 11) (f : Occupants)
    (p : ℝ × FiniteActionHistory (Fin 32)) (i : Fin 32) : ℝ :=
  (if p.1 ≤ ready then teachingDisplay reverse p.1 i else queryVector q i) +
    (if (ready : ℝ) < p.1 ∧ returned f p.2 i then 1 else 0) +
    (if 0 < p.1 then feedback p.2 i else 0)

theorem received_measurable (reverse : Bool) (q : Fin 11) (f : Occupants) :
    Measurable (received reverse q f) := by
  apply Measurable.of_eval
  intro i
  have hm : Measurable fun t ↦ teachingDisplay reverse t i := by
    unfold teachingDisplay Page.stepSignal Page.stepJump
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  have hp : Measurable fun p : ℝ × FiniteActionHistory (Fin 32) ↦
      if p.1 ≤ ready then teachingDisplay reverse p.1 i else queryVector q i :=
    (hm.comp measurable_fst).ite (measurableSet_le measurable_fst measurable_const) measurable_const
  have hr : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 32) |
      (ready : ℝ) < p.1 ∧ returned f p.2 i} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((returned_measurable f i).preimage measurable_snd)
  exact (hp.add (Measurable.ite hr measurable_const measurable_const)).add
    ((((measurable_pi_apply i).comp feedback_measurable).comp measurable_snd).ite
      (measurableSet_lt measurable_const measurable_fst) measurable_const)

theorem received_bounds (reverse : Bool) (q : Fin 11) (f : Occupants)
    (hf : OccupantsAllowed f) (p : ℝ × FiniteActionHistory (Fin 32)) (i : Fin 32) :
    0 ≤ received reverse q f p i ∧ received reverse q f p i ≤ 1 + ε := by
  have hb := feedback_bounds p.2 i
  have ht := teaching_display_bounds reverse p.1 i
  have hq : 0 ≤ queryVector q i ∧ queryVector q i ≤ 1 / 4 := by
    unfold queryVector; split_ifs <;> norm_num
  have hdis : returned f p.2 i → queryVector q i = 0 := by
    rintro ⟨c, _, hi⟩
    have hr := (hf c).2.2 i hi
    have hn : i ∉ queryMask q := by
      intro hi
      have hh := query_mask_range q i hi
      omega
    simp [queryVector, hn]
  unfold received
  by_cases htime : p.1 ≤ ready
  · simp only [htime, ↓reduceIte, not_lt.mpr htime, false_and]
    split_ifs <;> constructor <;> linarith [ε_pos]
  · have htime' : (ready : ℝ) < p.1 := lt_of_not_ge htime
    simp only [htime, htime', ↓reduceIte, true_and]
    by_cases hr : returned f p.2 i
    · rw [hdis hr]
      simp only [hr, ↓reduceIte]
      split_ifs <;> constructor <;> linarith [ε_pos]
    · simp only [hr, ↓reduceIte, add_zero]
      split_ifs <;> constructor <;> linarith [ε_pos]

variable {Ω : Type*} [MeasurableSpace Ω]

def world (noise : ℝ) (B : EquationGround Ω Coord) (reverse : Bool) (q : Fin 11)
    (f : Occupants) (hf : OccupantsAllowed f) : ConstructedWorld (mind noise) B where
  world := fun t h _ ↦ received reverse q f (t, h)
  causal := {
    joint := (received_measurable reverse q f).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    history_progressive := fun _ ↦ (received_measurable reverse q f).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd))))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨1 + ε, by linarith [ε_pos], fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by linarith [ε_pos] : (0 : ℝ) ≤ 1 + ε)).mpr fun i ↦ by
          change ‖received reverse q f (t, actionPast t h) i‖ ≤ 1 + ε
          rw [Real.norm_eq_abs, abs_of_nonneg (received_bounds reverse q f hf _ i).1]
          exact (received_bounds reverse q f hf _ i).2⟩ }
  nonnegative := fun _ h _ t _ i ↦ (received_bounds reverse q f hf _ i).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (Finset.mem_univ i))

theorem world_teaching (noise : ℝ) (B : EquationGround Ω Coord) (reverse : Bool)
    (q : Fin 11) (f : Occupants) (hf : OccupantsAllowed f) {t : ℝ}
    (ht : t ≤ ready) (h : FiniteActionHistory (Fin 32)) (z : Ω) (i : Fin 32) :
    0 ≤ strictPastInput (world noise B reverse q f hf).world t h z i - teachingDisplay reverse t i ∧
    strictPastInput (world noise B reverse q f hf).world t h z i - teachingDisplay reverse t i ≤ ε
        := by
  change 0 ≤ received reverse q f (t, actionPast t h) i - teachingDisplay reverse t i ∧
    received reverse q f (t, actionPast t h) i - teachingDisplay reverse t i ≤ ε
  simp only [received, ht, not_lt.mpr ht, ↓reduceIte, false_and, add_zero, add_sub_cancel_left]
  split_ifs
  · exact feedback_bounds _ _
  · exact ⟨le_rfl, ε_pos.le⟩

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank

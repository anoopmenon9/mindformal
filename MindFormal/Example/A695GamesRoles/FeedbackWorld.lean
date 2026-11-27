import MindFormal.Example.A695GamesRoles.FeedbackPreparation
import MindFormal.Example.A630GameLearning.World

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Feedback
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev RawHist := A630GameLearning.Source.Game.RawHist

/-- Benefit, cost and partner benefit are positive primary components.
The first focal act is retained; the partner's actual own act selects its
receipt. No preparation label or private parameter is an argument. -/
def payoff (focal partner : Fin 4 ⊕ Unit) (component : Fin 3) : ℝ :=
  match focal,partner with
  | .inl f,.inl p =>
      if component=0 then
        (if f=0 then (if p=0 then 4 else if p=1 then 0 else 0)
          else if f=1 then (if p=0 ∨ p=1 then 1 else 0) else 0)
      else if component=1 then (if f=0 ∧ p=1 then 2 else 0)
      else if f=0 ∧ p=0 then 2 else if f=1 ∧ p=1 then 1 else 0
  | _,_ => 0

theorem payoff_bounds (f p : Fin 4 ⊕ Unit) (c : Fin 3) :
    payoff f p c ∈ Icc (0:ℝ) 4 := by
  cases f <;> cases p <;> simp only [payoff]
  all_goals (try split_ifs) <;> norm_num

def ownMissing (h : RawHist) (k : ℕ) : Prop := ((h 1).val k).2 = .inr ()

theorem ownMissing_exists (h : RawHist) : ∃ k, ownMissing h k := by
  obtain ⟨k,hk⟩ := (h 1).property
  exact ⟨k,by rw [ownMissing,hk k le_rfl]; rfl⟩

def ownCount (h : RawHist) : ℕ := Nat.find (ownMissing_exists h)

def returnAt (k : ℕ) (h : RawHist) (c : Fin 3) : ℝ :=
  if k=0 then 0 else payoff ((h 0).val 0).2 ((h 1).val (k-1)).2 c

def returned (h : RawHist) (c : Fin 3) : ℝ := returnAt (ownCount h) h c

theorem returned_bounds (h : RawHist) (c : Fin 3) : returned h c ∈ Icc (0:ℝ) 4 := by
  unfold returned returnAt
  split_ifs
  · norm_num
  · exact payoff_bounds _ _ _

theorem ownMissing_measurable (k : ℕ) : MeasurableSet {h : RawHist | ownMissing h k} :=
  measurableSet_eq_fun (A630GameLearning.Source.Game.slot_measurable 1 k).snd
    (measurable_const (a:=(Sum.inr () : Fin 4 ⊕ Unit)))

theorem returnAt_measurable (k : ℕ) (c : Fin 3) :
    Measurable (fun h : RawHist ↦ returnAt k h c) := by
  unfold returnAt
  split_ifs
  · exact measurable_const
  · exact (measurable_of_countable (fun p : (Fin 4 ⊕ Unit)×(Fin 4 ⊕ Unit) ↦
      payoff p.1 p.2 c)).comp
      ((A630GameLearning.Source.Game.slot_measurable 0 0).snd.prodMk
        (A630GameLearning.Source.Game.slot_measurable 1 (k-1)).snd)

theorem returned_measurable (c : Fin 3) : Measurable (fun h : RawHist ↦ returned h c) :=
  Measurable.find (fun k ↦ returnAt_measurable k c) ownMissing_measurable ownMissing_exists

/-- Deterministic offered contexts are primitive experimental controls.
They have no access to the preparation arm or a mind's private state.
Reward/cost ports are reserved for receipts from actual commitments. -/
structure Offer where
  value : ℝ≥0 → Fin 2 → Fin 4 → ℝ
  measurable : Measurable value
  bound : ℕ
  bounds : ∀ t a i, value t a i ∈ Icc (0:ℝ) bound
  primary_zero : ∀ t a, value t a 2 = 0 ∧ value t a 3 = 0
  multiplier : ℕ
  multiplier_positive : 0 < multiplier

def scaled (O : Offer) (h : RawHist) (c : Fin 3) : ℝ :=
  returned h c/(O.multiplier : ℝ)

theorem scaled_bounds (O : Offer) (h : RawHist) (c : Fin 3) :
    scaled O h c ∈ Icc (0:ℝ) 4 := by
  have hK : (1 : ℝ) ≤ O.multiplier := by exact_mod_cast O.multiplier_positive
  have hp : (0 : ℝ) < O.multiplier := by exact_mod_cast O.multiplier_positive
  exact ⟨div_nonneg (returned_bounds h c).1 hp.le,
    (div_le_iff₀ hp).mpr (by linarith [(returned_bounds h c).2])⟩

theorem scaled_measurable (O : Offer) (c : Fin 3) : Measurable (fun h ↦ scaled O h c) :=
  (returned_measurable c).div_const _

def word (O : Offer) (t : ℝ≥0) (h : RawHist) (a : Fin 2) (i : Fin 4) : ℝ :=
  O.value t a i +
    if i=2 then scaled O h (if a=0 then 0 else 2)/8
    else if i=3 then (if a=0 then scaled O h 1 else 0) else 0

theorem word_bounds (O : Offer) (t : ℝ≥0) (h : RawHist) (a : Fin 2) (i : Fin 4) :
    word O t h a i ∈ Icc (0:ℝ) (O.bound+4) := by
  have ho := O.bounds t a i
  have hr := scaled_bounds O h 0
  have hp := scaled_bounds O h 2
  have hc := scaled_bounds O h 1
  unfold word
  split_ifs <;> constructor <;> linarith [ho.1,ho.2,hr.1,hr.2,hp.1,hp.2,hc.1,hc.2]

theorem word_measurable (O : Offer) :
    Measurable (fun p : ℝ≥0×RawHist ↦ word O p.1 p.2) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro i
  apply Measurable.add
  · exact ((measurable_pi_apply i).comp ((measurable_pi_apply a).comp O.measurable)).comp
      measurable_fst
  · split_ifs <;> first
    | exact ((scaled_measurable O _).comp measurable_snd).div_const 8
    | exact (scaled_measurable O 1).comp measurable_snd
    | exact measurable_const

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)

/-- Both arms use this SAME world. It evaluates only strict past marks;
the current focal commitment is not delivered before the partner's first
free act. Every later primary delivery reads the retained focal act and
the partner's latest actual own commitment. -/
def world (O : Offer) :
    PrimitiveWorld μ ℱ (fun _ : Fin 2 ↦ (Finset.univ : Finset (Fin 4))) where
  emit := fun t h _ ↦ word O t h
  joint := by
    let past : ℝ≥0×(ActionHistories (Fin 2) (fun _ ↦ 4)×Ω)→RawHist :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact (word_measurable O).comp (measurable_fst.prodMk hp)
  progressive := by
    intro H
    let : MeasurableSpace Ω := ℱ H
    let past : Iic H×(ActionHistories (Fin 2) (fun _ ↦ 4)×Ω)→RawHist :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact (word_measurable O).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk hp)
  common_bound := .of_forall fun _ _ _ ↦ ⟨O.bound+4,by positivity,fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (word_bounds O t _ a i).1]
    exact (word_bounds O t _ a i).2⟩
  nonnegative := fun t h _ a i ↦ (word_bounds O t _ a i).1
  off_sensed := fun _ _ _ _ i hi ↦ (hi (Finset.mem_univ i)).elim

end
end MindFormal.A695GamesRoles.Feedback

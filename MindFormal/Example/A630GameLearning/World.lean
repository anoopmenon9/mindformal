import MindFormal.Example.A630GameLearning.Admission
import MindFormal.Tools.A630GameLearning.Coefficients
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.GroupsWorld.PrimitiveWorld

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source.Game
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev RawHist := Fin 2→FiniteActionHistory (Fin 4)

def other (a : Fin 2) : Fin 2 := if a=0 then 1 else 0
def stage (own rival : Fin 4) : ℝ :=
  if own=0 then (if rival=0 then 1 else 1/2) else (if rival=0 then 0 else 1/4)
def benefit (own rival : Fin 4 ⊕ Unit) : ℝ :=
  match own,rival with
  | .inl i,.inl j => stage i j
  | _,_ => 0

theorem stage_bounds (i j : Fin 4) : stage i j ∈ Icc (0:ℝ) 1 := by
  unfold stage
  split_ifs <;> norm_num

theorem dominant (j : Fin 4) : (1/4:ℝ) ≤ stage 0 j-stage 1 j := by
  by_cases hj : j=0 <;> norm_num [stage,hj]

theorem benefit_bounds (i j : Fin 4 ⊕ Unit) : benefit i j ∈ Icc (0:ℝ) 1 := by
  cases i <;> cases j
  · exact stage_bounds _ _
  all_goals norm_num [benefit]

def missing (h : RawHist) (k : ℕ) : Prop :=
  ((h 0).val k).2 = .inr () ∨ ((h 1).val k).2 = .inr ()

theorem missing_exists (h : RawHist) : ∃ k, missing h k := by
  obtain ⟨k,hk⟩ := (h 0).property
  exact ⟨k,Or.inl (by rw [hk k le_rfl]; rfl)⟩

/-- The first uncompleted ordinal pair. Native chronological records have
no holes, so its predecessor is exactly the latest jointly completed pair. -/
def completed (h : RawHist) : ℕ := Nat.find (missing_exists h)

def returnAt (k : ℕ) (h : RawHist) (a : Fin 2) : ℝ :=
  if k=0 then 0 else benefit ((h a).val (k-1)).2 ((h (other a)).val (k-1)).2
def returned (h : RawHist) (a : Fin 2) : ℝ := returnAt (completed h) h a

theorem returned_bounds (h : RawHist) (a : Fin 2) : returned h a ∈ Icc (0:ℝ) 1 := by
  unfold returned returnAt
  split_ifs
  · norm_num
  · exact benefit_bounds _ _

theorem slot_measurable (a : Fin 2) (k : ℕ) :
    Measurable (fun h : RawHist ↦ (h a).val k) :=
  (measurable_pi_apply k).comp (measurable_subtype_coe.comp (measurable_pi_apply a))

theorem missing_measurable (k : ℕ) : MeasurableSet {h : RawHist | missing h k} := by
  exact (measurableSet_eq_fun (slot_measurable 0 k).snd
    (measurable_const (a:=(Sum.inr () : Fin 4 ⊕ Unit)))).union
    (measurableSet_eq_fun (slot_measurable 1 k).snd
      (measurable_const (a:=(Sum.inr () : Fin 4 ⊕ Unit))))

theorem returnAt_measurable (k : ℕ) (a : Fin 2) :
    Measurable (fun h : RawHist ↦ returnAt k h a) := by
  unfold returnAt
  split_ifs
  · exact measurable_const
  · exact (measurable_of_countable (fun p : (Fin 4 ⊕ Unit)×(Fin 4 ⊕ Unit) ↦
      benefit p.1 p.2)).comp
      ((slot_measurable a (k-1)).snd.prodMk (slot_measurable (other a) (k-1)).snd)

theorem returned_measurable (a : Fin 2) : Measurable (fun h : RawHist ↦ returned h a) := by
  exact Measurable.find (fun k ↦ returnAt_measurable k a) missing_measurable missing_exists

def word (z : ℝ) (t : ℝ≥0) (h : RawHist) (a : Fin 2) : Fin 4→ℝ :=
  ![if (t:ℝ)<1 then Comparison.presence z 0+1/40 else 9/40,
    if (t:ℝ)<1 then Comparison.presence z 1+1/40 else 9/40,
    returned h a/8,if completed h=0 then 0 else 1/8]

theorem word_bounds {z : ℝ} (hz : z ∈ Icc (-(1/10):ℝ) (1/10))
    (t : ℝ≥0) (h : RawHist) (a : Fin 2) (i : Fin 4) :
    word z t h a i ∈ Icc (0:ℝ) (13/40) := by
  have h0 := presence_bounds hz 0
  have h1 := presence_bounds hz 1
  have hr := returned_bounds h a
  fin_cases i <;> norm_num [word] <;> (try split_ifs) <;>
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,hr.1,hr.2]

theorem word_measurable (z : ℝ) : Measurable (fun p : ℝ≥0×RawHist ↦ word z p.1 p.2) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact Measurable.ite (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst)
      measurable_const) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst)
      measurable_const) measurable_const measurable_const
  · exact ((returned_measurable a).comp measurable_snd).div_const 8
  · exact Measurable.ite
      ((measurable_find missing_exists missing_measurable).comp measurable_snd (measurableSet_singleton 0))
      measurable_const measurable_const

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)

/-- Both arms use the same stage game. Each new receipt reads only strict
past marks, pairs them in ordinal order, and retains the preceding receipt
while either player's next mark is pending. -/
def world {z : ℝ} (hz : z ∈ Icc (-(1/10):ℝ) (1/10)) :
    PrimitiveWorld μ ℱ (fun _ : Fin 2 ↦ (Finset.univ : Finset (Fin 4))) where
  emit := fun t h _ ↦ word z t h
  joint := by
    let past : ℝ≥0×(ActionHistories (Fin 2) (fun _ ↦ 4)×Ω)→RawHist :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact (word_measurable z).comp (measurable_fst.prodMk hp)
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
    exact (word_measurable z).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk hp)
  common_bound := .of_forall fun _ _ _ ↦ ⟨1,by norm_num,fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (word_bounds hz t _ a i).1]
    exact (word_bounds hz t _ a i).2.trans (by norm_num)⟩
  nonnegative := fun t h _ a i ↦ (word_bounds hz t _ a i).1
  off_sensed := fun _ _ _ _ _ hi ↦ by simp at hi

end
end MindFormal.A630GameLearning.Source.Game

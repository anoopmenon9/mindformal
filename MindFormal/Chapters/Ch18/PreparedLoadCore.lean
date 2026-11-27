import MindFormal.Chapters.Ch18.PreparedLoadData
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.PreparedLoad
noncomputable section
open Set MeasureTheory ReadWitness
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

/-- Changing the competition protocol changes no coefficient or initial preparation of the
admitted mind. -/
theorem same_mind (a b : Fin 5) : (trial G hG a).mind = (trial G hG b).mind := rfl

/-- The complete denominator includes the third competing content. -/
theorem complete_pool (a : Fin 5) : (1/10 : ℚ) + ∑ i, input a i = pools a := by
  have h : ∀ a, (1/10 : ℚ) + ∑ i, input a i = pools a := by decide +kernel
  exact h a

/-- The rational target uses the complete declared pool, including the third presented
competitor. -/
theorem target_eq (a : Fin 5) (i : Fin 4) :
    (targetQ (1/10) (1/10) (input a) i : ℝ) =
      max ((input a i : ℝ)/(pools a : ℝ) - 1/10) 0 := by
  unfold targetQ
  rw [complete_pool]
  push_cast
  rfl

/-- Every declared comparison target is nonnegative by its original positive-part
definition. -/
theorem target_nonneg (a : Fin 5) (i : Fin 4) :
    0 ≤ (targetQ (1/10) (1/10) (input a) i : ℝ) := by rw [target_eq]; exact le_max_right _ _

/-- At any time within the certificate horizon the reference has the declared zero-start
exponential form. -/
theorem reference (a : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) (i : Fin 4) :
    (comparison G hG a).reference i t =
      (1 - Real.exp (-t)) * (targetQ (1/10) (1/10) (input a) i : ℝ) := by
  rw [target_cast]
  exact ReadWitness.reference_eq admitted G hG _ _ _ _ _ _ _ _ ht i

/-- Both the actual activity and the actual score pay at most the
predeclared common allowance, including the whole value bank. -/
theorem error_bound (a : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) (i : Fin 4) :
    (comparison G hG a).activityError i t ≤ error ∧ (output G hG a).error t i ≤ error := by
  have hnonneg : 0 ≤ (errorQ (1/10) (input a) coarse i : ℝ) :=
    by exact_mod_cast (error_checked a i).1
  have he := ReadWitness.error_le admitted G hG (input a) (input_nonneg a)
    (by norm_num) (writers_checked a) _ _ (input_nonneg a) (supports_checked a) ht i
    (by rw [← error_cast]; exact hnonneg)
  rw [← error_cast] at he
  have hn : ((errorQ (1/10) (input a) coarse i + 2/1000000000 + 1/1000000 : ℚ) : ℝ) ≤
      ((1/10000 : ℚ) : ℝ) := Rat.cast_le.mpr (error_checked a i).2
  push_cast at hn
  change (comparison G hG a).activityError i t ≤ _ at he
  constructor
  · unfold error
    linarith
  · rw [output,ReadWitness.output_error]
    simp only [ite_true]
    change (comparison G hG a).activityError i t + 1/1000000 ≤ error
    unfold error
    linarith

/-- Each load certificate has computed failure at most one millionth on the primitive
completed ground. -/
theorem failure (a : Fin 5) : (ownBox G hG a).errorProbability ≤ 1/1000000 :=
  failure_le admitted G hG (input a) (input_nonneg a) (by norm_num) (writers_checked a)

/-- The one-range case of item 1, on exactly one joint activity/score event.
The mass bound covers every time through ten; the declared read is at three. -/
theorem coefficient_event (a : Fin 5) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (ownBox G hG a).errorProbability ≤ G.μ.real good ∧
      ∀ ω ∈ good, (trial G hG a).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) 10, ∀ i,
          |((trial G hG a).supportHistory ω).x t i -
            (comparison G hG a).reference i t| ≤ error ∧
          |((trial G hG a).supportHistory ω).reads.scores false
            (((trial G hG a).supportHistory ω).realPath t) i -
              (output G hG a).score t i| ≤ error := by
  let C := comparison G hG a
  let R := output G hG a
  obtain ⟨good,hm,_,hp,he⟩ := R.refinement_event 0 (fun _ ↦ C.error)
    (fun _ _ _ ↦ univ) rfl (by omega) (by omega) (by norm_num [trial,experiment])
  refine ⟨good,hm,hp,fun ω hω ↦ ⟨(he ω hω).1,fun t ht i ↦ ?_⟩⟩
  have h := (he ω hω).2.1 0 le_rfl t ht i
  exact ⟨h.1.trans (error_bound G hG a ht i).1,h.2.trans (error_bound G hG a ht i).2⟩

/-- The same probability event has a native attention firing by the read,
and nonzero primary delivery in both value elements throughout the read. -/
theorem moving_reads (a : Fin 5) {ω : Ω}
    (hω : (trial G hG a).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ t ∈ Icc (0 : ℝ) 10, ∀ i,
      |((trial G hG a).supportHistory ω).x t i - (comparison G hG a).reference i t| ≤ error) :
    (∃ s ∈ Icc (0 : ℝ) 3, ∃ j,
      (trial G hG a).supportRecord 10 true 0 ω = (s,Sum.inl j)) ∧
    ∀ t ∈ Icc (0 : ℝ) 3, ∀ c, 0 < ((trial G hG a).supportHistory ω).reward t c := by
  have ha := abs_le.mp (hx 3 (by norm_num) (attentionPort a))
  rw [reference G hG a (by norm_num)] at ha
  have hT := target_nonneg a (attentionPort a)
  have hn : ((1/5 + 1/10000 : ℚ) : ℝ) <
      ((19/20*targetQ (1/10) (1/10) (input a) (attentionPort a) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr (attention_checked a)
  push_cast at hn
  have hd := LoadRegions.example_decay.2
  have hα : (1/5 : ℝ) ≤ ((trial G hG a).supportHistory ω).x 3 (attentionPort a) := by
    unfold error at ha
    nlinarith [ha.1]
  refine ⟨?_,?_⟩
  · exact attention_by admitted G hG _ _ (by norm_num) (attentionPort a)
      (by norm_num at hα ⊢; exact hα)
  · intro t ht c
    have hu := (ownBox G hG a).input_mem hω (mem_univ ω) ⟨ht.1,ht.2.trans (by norm_num)⟩
    exact primary_positive admitted _ (input_nonneg a) _ (fun i ↦ (hu i).1) 0
      (by norm_num [input]) c

end
end MindFormal.PreparedLoad

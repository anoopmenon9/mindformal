import MindFormal.Chapters.Ch18.PreparedLoadReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.PreparedLoad
noncomputable section
open Set MeasureTheory ReadWitness
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

/-- The score reference is exactly the held curve to which the existing
finite native race theorem applies. Actual values still pay their error. -/
theorem race_curve (a : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) (i : Fin 4) :
    (output G hG a).score t i =
      referenceActivity 1 (targetQ (1/10) (1/10) (input a) i) 0 t + 1/5 - (need i : ℝ) := by
  rw [output,ReadWitness.score_eq _ _ _ _ _ _ _ _ _ _ _ ht]
  change (comparison G hG a).reference i t + (values i 0 : ℝ) = _
  rw [reference G hG a ht]
  simp only [referenceActivity,one_mul,neg_mul]
  unfold need
  push_cast
  ring

/-- Exactly the two compared ports are enabled outputs of the original admitted mind. -/
theorem output_mask (a : Fin 5) (i : Fin 4) :
    (trial G hG a).mind.reads.outputs i = true ↔ i.val < 2 := by
  change decide (i.val < 2) = true ↔ _
  simp

/-- The first four pools produce an actual first native act by three,
with the raised/lowered race inequalities checked from the data. -/
theorem first_act_of_enclosure (a : Fin 5) (ha : a.val < 4) {ω : Ω}
    (hs : ∀ t ∈ Icc (0 : ℝ) 10, ∀ i,
      |((trial G hG a).supportHistory ω).reads.scores false
        (((trial G hG a).supportHistory ω).realPath t) i - (output G hG a).score t i| ≤ error) :
    ∃ t ∈ Icc (0 : ℝ) 3,
      (trial G hG a).supportRecord 3 false 0 ω = (t,Sum.inl (winner a)) := by
  let E := trial G hG a
  let S := (E.supportHistory ω).native 3 false
  have hbar : E.mind.reads.actionBar = (1/5 : ℝ) := by
    norm_num [E,trial,experiment,mind,RationalMind.toInstance,data]
  have hn (j : Fin 4) : error < (need j : ℝ) := by
    have hh : ((1/10000 : ℚ) : ℝ) < (need j : ℝ) :=
      Rat.cast_lt.mpr ((race_checked a ha).1 j)
    norm_num [error] at hh ⊢
    exact hh
  have hc : ∀ t ∈ Icc (0 : ℝ) 3, ∀ j,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) j -
        (referenceActivity 1 (targetQ (1/10) (1/10) (input a) j) 0 t +
          E.mind.reads.actionBar - (need j : ℝ))| ≤ error := by
    intro t ht j
    rw [hbar,← race_curve G hG a ⟨ht.1,ht.2.trans (by norm_num)⟩]
    exact hs t ⟨ht.1,ht.2.trans (by norm_num)⟩ j
  have hw : E.mind.reads.outputs (winner a) = true := by
    apply (output_mask G hG a _).mpr
    unfold winner
    split <;> decide
  have hd : (need (winner a) : ℝ) + error ≤
      referenceActivity 1 (targetQ (1/10) (1/10) (input a) (winner a)) 0 3 := by
    have hh : ((need (winner a) + 1/10000 : ℚ) : ℝ) <
        ((19/20*targetQ (1/10) (1/10) (input a) (winner a) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (race_checked a ha).2.1
    push_cast at hh
    norm_num only [referenceActivity,neg_mul,one_mul]
    unfold error
    nlinarith [LoadRegions.example_decay.2,target_nonneg a (winner a)]
  have hp : ∀ j : Fin 4, j ≠ winner a → E.mind.reads.outputs j = true →
      0 < (targetQ (1/10) (1/10) (input a) j : ℝ) →
      ((need (winner a) : ℝ) + error) * (targetQ (1/10) (1/10) (input a) j : ℝ) <
        ((need j : ℝ) - error) * (targetQ (1/10) (1/10) (input a) (winner a) : ℝ) := by
    intro j hj hm _
    have hh : (((need (winner a) + 1/10000) *
        targetQ (1/10) (1/10) (input a) j : ℚ) : ℝ) <
        (((need j - 1/10000) * targetQ (1/10) (1/10) (input a) (winner a) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr ((race_checked a ha).2.2 j hj ((output_mask G hG a j).mp hm))
    push_cast at hh
    exact hh
  obtain ⟨t,ht,he⟩ := native_finite_inner_coordinates E.mind.reads.outputs
    E.mind.reads.actionBar 1 3 (fun _ ↦ error)
    (fun j ↦ (targetQ (1/10) (1/10) (input a) j : ℝ)) (fun j ↦ (need j : ℝ))
    (fun t j ↦ (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) j)
    (S.search 0) S.initial_release (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num [error]) hn hc (winner a) hw hd hp
  refine ⟨t,ht,?_⟩
  rw [E.support_record_eq 3 false 0 ω,show ((3 : ℝ≥0) : ℝ) = 3 by norm_num,he]
  rfl

/-- At the last pool all enabled outputs remain below the act bar.
Attention still fires there, as certified separately on the same event. -/
theorem no_act_of_enclosure {ω : Ω}
    (hs : ∀ t ∈ Icc (0 : ℝ) 10, ∀ i,
      |((trial G hG 4).supportHistory ω).reads.scores false
        (((trial G hG 4).supportHistory ω).realPath t) i - (output G hG 4).score t i| ≤ error) :
    (trial G hG 4).supportRecord 3 false 0 ω = emptyActionSlot (Fin 4) := by
  let E := trial G hG 4
  let S := (E.supportHistory ω).native 3 false
  have he : (S.search 0).event = none := by
    apply (native_none_iff (S.search 0)).mpr
    intro t ht j
    rw [S.initial_release] at ht
    change (if E.mind.reads.outputs j then
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) j -
        E.mind.reads.actionBar else -1) < 0
    split_ifs with hm
    · have ht10 : t ∈ Icc (0 : ℝ) 10 := ⟨ht.1,ht.2.trans (by norm_num)⟩
      have hh := (abs_le.mp (hs t ht10 j)).2
      rw [race_curve G hG 4 ht10] at hh
      have hb : ((targetQ (1/10) (1/10) (input 4) j + values j 0 + 1/10000 : ℚ) : ℝ) <
          ((1/5 : ℚ) : ℝ) := Rat.cast_lt.mpr
        (deferral_checked j ((output_mask G hG 4 j).mp hm))
      push_cast at hb
      have hbar : E.mind.reads.actionBar = (1/5 : ℝ) := by
        norm_num [E,trial,experiment,mind,RationalMind.toInstance,data]
      rw [hbar]
      norm_num only [referenceActivity,neg_mul,one_mul] at hh
      unfold need at hh
      push_cast at hh
      unfold error at hh
      nlinarith [Real.exp_pos (-t),target_nonneg 4 j]
    · norm_num
  rw [E.support_record_eq 3 false 0 ω,show ((3 : ℝ≥0) : ℝ) = 3 by norm_num,he]
  rfl

end
end MindFormal.PreparedLoad

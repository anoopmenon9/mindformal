import MindFormal.Chapters.Ch13.DescribedNative
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.DescribedChoice
noncomputable section
open Set
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Maximality of an attained native output applies to every other output:
an unqualified alternative is already below the qualified winner. -/
theorem native_score_maximal (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (k : ℕ) (ω : Ω) (t : ℝ) (w i : Fin N)
    (he : E.supportRecord H false k ω=(t,Sum.inl w))
    (hi : E.mind.reads.outputs i=true) :
    E.mind.reads.scores false ((E.supportHistory ω).realPath t) i ≤
      E.mind.reads.scores false ((E.supportHistory ω).realPath t) w := by
  let S := ((E.supportHistory ω).native H false).search k
  have hev : S.event=some (t,w) := (E.support_record_event_iff H false k ω t w).mp he
  have hq := (S.attained t w hev).2.2
  change 0 ≤ (if E.mind.reads.outputs w then
    E.mind.reads.scores false ((E.supportHistory ω).realPath t) w-E.mind.reads.actionBar else -1) at hq
  split_ifs at hq with hw
  · by_cases hqi : E.mind.reads.actionBar ≤ E.mind.reads.scores false ((E.supportHistory ω).realPath t) i
    · have hm := S.maximal t w hev i (by
        change 0 ≤ (if E.mind.reads.outputs i then
          E.mind.reads.scores false ((E.supportHistory ω).realPath t) i-E.mind.reads.actionBar else -1)
        rw [ite_eq_left hi]
        linarith)
      exact hm
    · linarith [lt_of_not_ge hqi]
  · norm_num at hq

/-- A native answer can lose at most twice the proved read error in the
verified reference. This is derived from the actual search's maximality. -/
theorem native_reference_gap (E : StateExperiment Ω N n T Λ J)
    (endTime H p : ℝ≥0) (k : ℕ) (ω : Ω)
    (R : FrozenReference E.mind.drift H) (e : ℝ)
    (t : HorizonTime H) (w i : Fin N)
    (he : E.supportRecord endTime false k ω=((p : ℝ)+t,Sum.inl w))
    (hi : E.mind.reads.outputs i=true)
    (herr : ∀ i, |E.mind.reads.scores false ((E.supportHistory ω).realPath ((p : ℝ)+t)) i-
      referenceScore E R t i| ≤ e) :
    referenceScore E R t i-referenceScore E R t w ≤ 2*e := by
  have hm := native_score_maximal E endTime k ω ((p : ℝ)+t) w i he hi
  linarith [(abs_le.mp (herr i)).1,(abs_le.mp (herr w)).2]

end
end MindFormal.DescribedChoice

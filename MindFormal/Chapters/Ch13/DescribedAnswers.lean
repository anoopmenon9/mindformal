import MindFormal.Chapters.Ch13.DescribedNative
import MindFormal.Equations.PassageContinuation
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Qualification forces an actual answer. Only labels outside the allowed
set need a dominance test; an unresolved binary comparison may return either
of its two labels. All tests concern reference scores, never native acts. -/
theorem reference_answers (E : StateExperiment Ω N n T Λ J)
    (endTime H p : ℝ≥0) (k : ℕ) (ω : Ω)
    (R : FrozenReference E.mind.drift H) (e : ℝ)
    (L U r : ℝ) (hL : 0 ≤ L) (hLU : L ≤ U) (hUH : U ≤ H)
    (hr0 : 0 ≤ r) (hrU : r ≤ U) (hpH : p+H ≤ endTime)
    (hrelease : ((E.supportHistory ω).native endTime false).release k=(p : ℝ)+r)
    (answers : Set (Fin N)) (a : Fin N) (ha : E.mind.reads.outputs a=true)
    (herror : ∀ t : HorizonTime H, ∀ i,
      |E.mind.reads.scores false ((E.supportHistory ω).realPath ((p : ℝ)+t)) i-
        referenceScore E R t i| ≤ e)
    (hbefore : ∀ t : HorizonTime H, r ≤ (t : ℝ) → (t : ℝ) < L →
      ∀ i, E.mind.reads.outputs i=true → referenceScore E R t i+e < E.mind.reads.actionBar)
    (hqual : E.mind.reads.actionBar ≤ referenceScore E R ⟨U,hL.trans hLU,hUH⟩ a-e)
    (houtside : ∀ t : HorizonTime H, (t : ℝ) ∈ Icc L U →
      ∀ i, i ∉ answers → E.mind.reads.outputs i=true →
      E.mind.reads.actionBar ≤ referenceScore E R t i+e →
      ∃ w, E.mind.reads.outputs w=true ∧
        referenceScore E R t i+e < referenceScore E R t w-e) :
    ∃ t ∈ Icc ((p : ℝ)+L) ((p : ℝ)+U), ∃ w ∈ answers,
      E.supportRecord endTime false k ω=(t,Sum.inl w) := by
  let P := E.supportHistory ω
  let S := (P.native endTime false).search k
  have herr (t : ℝ) (ht : t ∈ Icc (p : ℝ) ((p : ℝ)+H)) (i : Fin N) :
      |P.reads.scores false (P.realPath t) i-referenceScore E R
        ⟨t-p,by constructor <;> linarith [ht.1,ht.2]⟩ i| ≤ e := by
    change |E.mind.reads.scores false ((E.supportHistory ω).realPath t) i-
      referenceScore E R ⟨t-p,by constructor <;> linarith [ht.1,ht.2]⟩ i| ≤ e
    have heq : (p : ℝ)+(t-p)=t := by ring
    simpa only [heq] using herror ⟨t-p,by constructor <;> linarith [ht.1,ht.2]⟩ i
  have hqual' : 0 ≤ P.reads.guards false (P.realPath ((p : ℝ)+U)) a := by
    change 0 ≤ (if E.mind.reads.outputs a then
      P.reads.scores false (P.realPath ((p : ℝ)+U)) a-E.mind.reads.actionBar else -1)
    rw [ite_eq_left ha]
    have hh := abs_le.mp (herror ⟨U,hL.trans hLU,hUH⟩ a)
    change -e ≤ P.reads.scores false (P.realPath ((p : ℝ)+U)) a-
      referenceScore E R ⟨U,hL.trans hLU,hUH⟩ a ∧ _ at hh
    linarith [hh.1]
  obtain ⟨t,w,he,htU⟩ := native_qualified_by S
    ⟨by change (P.native endTime false).release k ≤ _; rw [hrelease]; linarith,
      by
        have hh : (p : ℝ)+(H : ℝ) ≤ endTime := by exact_mod_cast hpH
        linarith⟩ a hqual'
  obtain ⟨hrt,_,hqw⟩ := S.attained t w he
  have hpt : (p : ℝ) ≤ t := by
    change (P.native endTime false).release k ≤ t at hrt
    rw [hrelease] at hrt
    linarith
  have htH : t ≤ (p : ℝ)+H := by linarith
  have hw : E.mind.reads.outputs w=true := by
    change 0 ≤ (if E.mind.reads.outputs w then
      P.reads.scores false (P.realPath t) w-E.mind.reads.actionBar else -1) at hqw
    split_ifs at hqw with h
    · exact h
    · norm_num at hqw
  have hbar : E.mind.reads.actionBar ≤ P.reads.scores false (P.realPath t) w := by
    change 0 ≤ (if E.mind.reads.outputs w then
      P.reads.scores false (P.realPath t) w-E.mind.reads.actionBar else -1) at hqw
    rw [ite_eq_left hw] at hqw
    linarith
  have hew := abs_le.mp (herr t ⟨hpt,htH⟩ w)
  have hLt : (p : ℝ)+L ≤ t := by
    by_contra hn
    have hh := hbefore ⟨t-p,by constructor <;> linarith⟩
      (by change (P.native endTime false).release k ≤ t at hrt; rw [hrelease] at hrt; linarith)
      (by linarith) w hw
    linarith [hew.2]
  have hwa : w ∈ answers := by
    by_contra hn
    obtain ⟨i,hi,hd⟩ := houtside ⟨t-p,by constructor <;> linarith⟩
      ⟨by linarith,by linarith⟩ w hn hw (by linarith [hew.2])
    have hei := abs_le.mp (herr t ⟨hpt,htH⟩ i)
    have hqi : 0 ≤ P.reads.guards false (P.realPath t) i := by
      change 0 ≤ (if E.mind.reads.outputs i then
        P.reads.scores false (P.realPath t) i-E.mind.reads.actionBar else -1)
      rw [ite_eq_left hi]
      linarith [hei.1,hew.2]
    have hm := S.maximal t w he i hqi
    linarith [hei.1,hew.2]
  exact ⟨t,⟨hLt,htU⟩,w,hwa,by rw [E.support_record_eq endTime false k ω,he]; rfl⟩

end
end MindFormal.DescribedChoice

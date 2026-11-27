import MindFormal.Chapters.Ch07.PracticeSequence
import MindFormal.Chapters.Ch07.SavingsRead
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! LI1 paragraph 2 and LI2 paragraph 1: correct complete finite native
sequences, selected elapsed intervals, savings against a fixed original time,
and a fixed task score. Every actual release is derived by V. -/
namespace MindFormal.SequenceRead
noncomputable section
open Set
open scoped BigOperators
variable {A : Type*} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def eventTime (G : PhysicalGlobalData N n T Λ) (H : ℝ) (k : ℕ) :=
  (((G.native H false).search k).event.map Prod.fst).getD 0

def duration {K : ℕ} (G : PhysicalGlobalData N n T Λ) (H : ℝ) (coeff : Fin K → ℝ) :=
  ∑ q, coeff q*eventTime G H q.val

theorem compare (G : A → PhysicalGlobalData N n T Λ) (H : ℝ) {K : ℕ}
    (label : A → Fin K → Fin N) (center radius phase coeff : A → Fin K → ℝ)
    (hr : ∀ a q, 0 ≤ radius a q)
    (hl : ∀ a q, 0 ≤ center a q-radius a q) (hH : ∀ a q, center a q+radius a q ≤ H)
    (hout : ∀ a q, (G a).reads.outputs (label a q)=true)
    (before : ∀ a q t, phase a q ≤ t → t < center a q-radius a q →
      ∀ j, (G a).reads.outputs j=true → PracticeSequence.score (G a) t j < (G a).reads.actionBar)
    (winner : ∀ a q, (G a).reads.actionBar ≤ PracticeSequence.score (G a) (center a q+radius a q) (label a q))
    (rivals : ∀ a q, ∀ t ∈ Icc (center a q-radius a q) (center a q+radius a q), ∀ j,
      j ≠ label a q → (G a).reads.outputs j=true →
      (G a).reads.actionBar ≤ PracticeSequence.score (G a) t j →
      PracticeSequence.score (G a) t j ≤ PracticeSequence.score (G a) t (label a q) ∧
      (PracticeSequence.score (G a) t j=PracticeSequence.score (G a) t (label a q) → label a q ≤ j))
    (initial : ∀ a (h : 0<K), phase a ⟨0,h⟩ ≤ 0)
    (next : ∀ a (q : Fin K) (h : q.val+1<K),
      phase a ⟨q.val+1,h⟩ ≤ center a q-radius a q+(G a).pause false ∧
      center a q+radius a q+(G a).pause false ≤ center a ⟨q.val+1,h⟩+radius a ⟨q.val+1,h⟩)
    (original : ℝ) (horiginal : 0 < original) (efficiency : ℝ → ℝ) (range : Set ℝ)
    (hrange : ∀ a t, |t-(∑ q, coeff a q*center a q)| ≤ (∑ q, |coeff a q| * radius a q) → t ∈ range)
    (hscore : AntitoneOn efficiency range) :
    let time := fun a ↦ duration (G a) H (coeff a)
    let barTime := fun a ↦ ∑ q, coeff a q*center a q
    let error := fun a ↦ ∑ q, |coeff a q| * radius a q
    (∀ a q, ∃ t, (((G a).native H false).search q.val).event=some (t,label a q) ∧
      |t-center a q| ≤ radius a q) ∧
    (∀ a, |time a-barTime a| ≤ error a) ∧
    ∀ slow fast, error slow+error fast ≤ barTime slow-barTime fast →
      time fast ≤ time slow ∧ (1-time slow/original ≤ 1-time fast/original) ∧
      efficiency (time slow) ≤ efficiency (time fast) ∧
      (error slow+error fast < barTime slow-barTime fast →
        time fast < time slow ∧ 1-time slow/original < 1-time fast/original) := by
  intro time barTime error
  have events a := PracticeSequence.windows (G a) H (label a) (center a) (radius a) (phase a)
    (hr a) (hl a) (hH a) (hout a) (before a) (winner a) (rivals a) (initial a) (next a)
  have timing a : |time a-barTime a| ≤ error a := by
    apply finite_contrast_error (coeff a) (fun q ↦ eventTime (G a) H q.val) (center a) (radius a)
    intro q
    obtain ⟨t,he,ht⟩ := events a q
    simpa [eventTime,he] using ht
  refine ⟨events,timing,fun slow fast margin ↦ ?_⟩
  have hs := abs_le.mp (timing slow)
  have hf := abs_le.mp (timing fast)
  have htime : time fast ≤ time slow := by linarith
  refine ⟨htime,?_,hscore (hrange fast _ (timing fast)) (hrange slow _ (timing slow)) htime,fun hstrict ↦ ?_⟩
  · exact sub_le_sub_left (div_le_div_of_nonneg_right htime horiginal.le) 1
  · have hlt : time fast < time slow := by linarith
    exact ⟨hlt,sub_lt_sub_left ((div_lt_div_iff_of_pos_right horiginal).mpr hlt) 1⟩

end
end MindFormal.SequenceRead

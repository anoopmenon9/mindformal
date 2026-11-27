import MindFormal.Run.GivenHistoryRecords.Windows
import MindFormal.Run.GivenHistoryRecords.Laws
import MindFormal.Tools.FiniteMargins
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.GivenHistoryRecords
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def eventTime (E : Candidate (Ω := Ω) (A := A) (J := J) (N := N)
    (n := n) (V := V) (Λ := Λ)) (H : ℝ≥0) (a : A) (ω : Ω) (k : ℕ) :=
  (((search E.history.observed H a ω k).event).map Prod.fst).getD 0

def duration {K : ℕ} (E : Candidate (Ω := Ω) (A := A) (J := J) (N := N)
    (n := n) (V := V) (Λ := Λ)) (H : ℝ≥0) (a : A) (ω : Ω) (coeff : Fin K → ℝ) :=
  ∑ q, coeff q * eventTime E H a ω q.val

theorem comparison {Ξ : Type*}
    (Ev : Ξ → Candidate (Ω := Ω) (A := A) (J := J) (N := N)
      (n := n) (V := V) (Λ := Λ)) (ω : Ξ → Ω) (H : ℝ≥0) (a : A) {K : ℕ}
    (label : Ξ → Fin K → Fin (N a)) (center radius phase coeff : Ξ → Fin K → ℝ)
    (tests : ∀ e, WindowTests (Ev e).history.observed H a (ω e)
      (label e) (center e) (radius e) (phase e))
    (original : ℝ) (horiginal : 0 < original) (efficiency : ℝ → ℝ) (range : Set ℝ)
    (hrange : ∀ e t, |t-(∑ q, coeff e q*center e q)| ≤
      (∑ q, |coeff e q| * radius e q) → t ∈ range)
    (hscore : AntitoneOn efficiency range) :
    let time := fun e ↦ duration (Ev e) H a (ω e) (coeff e)
    let barTime := fun e ↦ ∑ q, coeff e q*center e q
    let error := fun e ↦ ∑ q, |coeff e q| * radius e q
    (∀ e q, ∃ t, (search (Ev e).history.observed H a (ω e) q.val).event=some (t,label e q) ∧
      ((Ev e).history.observed.records H (ω e) a false).val.val q.val=(t,Sum.inl (label e q)) ∧
      |t-center e q| ≤ radius e q) ∧
    (∀ e, |time e-barTime e| ≤ error e) ∧
    ∀ slow fast, error slow+error fast ≤ barTime slow-barTime fast →
      time fast ≤ time slow ∧ (1-time slow/original ≤ 1-time fast/original) ∧
      efficiency (time slow) ≤ efficiency (time fast) ∧
      (error slow+error fast < barTime slow-barTime fast →
        time fast < time slow ∧ 1-time slow/original < 1-time fast/original) := by
  intro time barTime error
  have events e := windows_of_tests (Ev e).history.observed H a (ω e)
    (label e) (center e) (radius e) (phase e) (tests e)
  have timing e : |time e-barTime e| ≤ error e := by
    apply finite_contrast_error (coeff e) (fun q ↦ eventTime (Ev e) H a (ω e) q.val)
      (center e) (radius e)
    intro q
    obtain ⟨t,he,_,ht⟩ := events e q
    simpa [eventTime,he] using ht
  refine ⟨events,timing,fun slow fast margin ↦ ?_⟩
  have hs := abs_le.mp (timing slow)
  have hf := abs_le.mp (timing fast)
  have htime : time fast ≤ time slow := by linarith
  refine ⟨htime,?_,hscore (hrange fast _ (timing fast)) (hrange slow _ (timing slow)) htime,
    fun hstrict ↦ ?_⟩
  · exact sub_le_sub_left (div_le_div_of_nonneg_right htime horiginal.le) 1
  · have hlt : time fast < time slow := by linarith
    exact ⟨hlt,sub_lt_sub_left ((div_lt_div_iff_of_pos_right horiginal).mpr hlt) 1⟩


end
end MindFormal.GivenHistoryRecords

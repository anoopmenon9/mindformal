import MindFormal.Chapters.Ch16.A695LogicPaper.DrawFamily

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set A595Paper Logic.L82.Paper
open scoped NNReal

/-- The prepared native start has the same strict initial margin for every
admissible choice of the Draw parameters and every finite entering value. -/
theorem initial_score_error (n : ℕ) (P : EnvelopeParameters n)
    (v : Fin (n+4) → PageFamily.Values) (c : Bool) (i : Fin (n+4)) :
    |P.parameters.mind.reads.scores c (preparedStart n v) i-preparedActivity n i|<
      2*P.parameters.χ := by
  have hh := PageFamily.score_error P.parameters.χ_pos (preparedActivity n i,v i)
  cases c <;> exact hh

theorem initial_score_margins (n : ℕ) (P : EnvelopeParameters n)
    (v : Fin (n+4) → PageFamily.Values) (c : Bool) :
    (40/100 : ℝ)<P.parameters.mind.reads.scores c (preparedStart n v) 0 ∧
      ∀ i : Fin (n+4),i≠0 →
        P.parameters.mind.reads.scores c (preparedStart n v) i<13/100 := by
  have hn : (4 : ℝ) ≤ n+4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := room_bounds hn
  have hχ : P.parameters.χ ≤ 1/16384 :=
    P.χ_bound.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  constructor
  · have he := (abs_lt.mp (initial_score_error n P v c 0)).1
    simp only [preparedActivity,ite_true] at he
    linarith
  · intro i hi
    have he := (abs_lt.mp (initial_score_error n P v c i)).2
    rw [preparedActivity,ite_eq_right hi] at he
    linarith [hm.2]

theorem initial_native_act (n : ℕ) (P : EnvelopeParameters n)
    (v : Fin (n+4) → PageFamily.Values)
    (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hstart : G.start=preparedStart n v) (hreads : G.reads=P.parameters.mind.reads)
    (H : ℝ≥0) (c : Bool) :
    ((G.native H c).search 0).event=some (0,0) := by
  have hpath : G.realPath 0=preparedStart n v := by
    apply Subtype.ext
    exact (physicalGlobal_state_zero G).trans (congrArg Subtype.val hstart)
  have hm := initial_score_margins n P v c
  have hg : 0 ≤ G.reads.guards c (G.realPath 0) 0 := by
    rw [hpath,hreads]
    cases c with
    | false =>
      change 0 ≤ P.parameters.mind.reads.scores false (preparedStart n v) 0-3/10
      linarith [hm.1]
    | true =>
      change 0 ≤ min (preparedActivity n 0-1/5)
        (P.parameters.mind.reads.scores true (preparedStart n v) 0-1/4)
      apply le_min
      · norm_num [preparedActivity]
      · linarith [hm.1]
  apply (native_event_iff ((G.native H c).search 0) 0).2
  refine ⟨?_,H.coe_nonneg,hg,?_,?_,?_⟩
  · rw [(G.native H c).initial_release]
  · intro s hs hs0 _
    rw [(G.native H c).initial_release] at hs
    exact False.elim (not_lt_of_ge hs hs0)
  · intro j _
    rw [hpath,hreads]
    by_cases hj : j=0
    · subst j
      exact le_rfl
    · exact (hm.2 j hj).le.trans (by linarith [hm.1])
  · intro j _ _
    exact Fin.zero_le j

end
end MindFormal.A695LogicPaper.PrivatePaper

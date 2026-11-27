import MindFormal.Chapters.Ch10.L82.PrimitivePreparation

set_option linter.style.header false
set_option linter.style.whitespace false

/-! A unit ordinary command's actual native output and awareness read,
conditional on the still-unfinished full target/row enclosure. Scores read
all current values, and the output time is the actual release after the
preceding native act. No external decoder supplies the chosen command. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set
open scoped NNReal

variable {N : ℕ}

theorem computational_score_error (P : ComputationalParameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (t : ℝ) (c : Bool) (i : Fin N) :
    |P.mind.reads.scores c (G.realPath t) i-G.x t i|<2*P.χ := by
  have h := PageFamily.score_error P.χ_pos (G.x t i,mindValue (G.state t) i)
  cases c <;> exact h

theorem computational_unit_scores (P : ComputationalParameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hdata : G.data=P.mind.drift)
    (hχ : P.χ ≤ 1/(4096*(N:ℝ))) (correct : Fin N)
    (hnoise : ∀ i,∀ s∈Icc (0:ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom N)
    (hforeground : ∀ s∈Icc (0:ℝ) 1,(41/100:ℝ) ≤ G.target correct s)
    (hbackground : ∀ i,i≠correct → ∀ s∈Icc (0:ℝ) 1,G.target i s ≤ 12/100)
    (hinitial : ∀ i,i≠correct → G.x 0 i ≤ 11/10) (c : Bool) :
    (40/100:ℝ)<P.mind.reads.scores c (G.realPath 1) correct ∧
      (∀ i,i≠correct → P.mind.reads.scores c (G.realPath 1) i<13/100) ∧
      (1/5:ℝ) ≤ G.x 1 correct ∧ (∀ i,i≠correct → ¬ (1/5:ℝ) ≤ G.x 1 i) := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast P.size
  have hν : 20 ≤ G.data.activity.ν := by rw [hdata]; exact P.ν_lower
  have hc := (le_div_iff₀ (by positivity : (0:ℝ)<4096*N)).mp hχ
  have hχb : P.χ ≤ 1/16384 := by nlinarith [P.χ_pos]
  have hx := actual_foreground_unit G correct hN hν (hnoise correct) hforeground
  have hb (i : Fin N) (hi : i≠correct) :=
    actual_background_unit G i hN hν (hinitial i hi) (hnoise i) (hbackground i hi)
  have he := (abs_lt.mp (computational_score_error P G 1 c correct)).1
  refine ⟨by linarith,?_,by linarith,?_⟩
  · intro i hi
    have hv := (abs_lt.mp (computational_score_error P G 1 c i)).2
    linarith [hb i hi]
  · intro i hi
    exact not_le.mpr (by linarith [hb i hi])

/-- A sole foreground wins the actual V race at its next release.
The preceding act's positive pause excludes every earlier new output.
The declaration uses the actual schedule, including its label tie rule. -/
theorem native_next_command (P : ComputationalParameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hreads : G.reads=P.mind.reads)
    (hpause : G.pause=P.mind.pause) (H : ℝ≥0) (hH : (1:ℝ) ≤ H)
    (start correct : Fin N)
    (hfirst : ((G.native H false).search 0).event=some (0,start))
    (hfront : (40/100:ℝ)<G.reads.scores false (G.realPath 1) correct)
    (hback : ∀ i,i≠correct → G.reads.scores false (G.realPath 1) i<13/100) :
    ((G.native H false).search 1).event=some (1,correct) := by
  have hr := (G.native H false).next_release 0 0 start hfirst
  have hp : G.pause false=1 := by rw [hpause]; rfl
  simp only [zero_add,hp] at hr
  have hg : 0 ≤ G.reads.guards false (G.realPath 1) correct := by
    rw [hreads]
    rw [hreads] at hfront
    change 0 ≤ P.mind.reads.scores false (G.realPath 1) correct-3/10
    linarith
  apply (native_event_iff ((G.native H false).search 1) correct).2
  refine ⟨by rw [hr],hH,hg,?_,?_,?_⟩
  · intro s hs hs1 _
    rw [hr] at hs
    exact False.elim (not_lt_of_ge hs hs1)
  · intro i _
    by_cases hi : i=correct
    · subst i
      exact le_rfl
    · exact (hback i hi).le.trans (by linarith)
  · intro i _ heq
    by_cases hi : i=correct
    · subst i
      exact le_rfl
    · exact False.elim (by linarith [hback i hi])

/-- The source's final read can be evaluated at an actual native act
once the full unit enclosure has been proved. This implication retains
all target, initial envelope and complete innovation premises explicitly;
it is not the missing physical paper-program construction. -/
theorem ordinary_command_and_awareness (P : ComputationalParameters N)
    (G : PhysicalGlobalData N 2 Unit Unit)
    (hdata : G.data=P.mind.drift) (hreads : G.reads=P.mind.reads)
    (hpause : G.pause=P.mind.pause) (hχ : P.χ ≤ 1/(4096*(N:ℝ)))
    (H : ℝ≥0) (hH : (1:ℝ) ≤ H) (start correct : Fin N)
    (hfirst : ((G.native H false).search 0).event=some (0,start))
    (hnoise : ∀ i,∀ s∈Icc (0:ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom N)
    (hforeground : ∀ s∈Icc (0:ℝ) 1,(41/100:ℝ) ≤ G.target correct s)
    (hbackground : ∀ i,i≠correct → ∀ s∈Icc (0:ℝ) 1,G.target i s ≤ 12/100)
    (hinitial : ∀ i,i≠correct → G.x 0 i ≤ 11/10) :
    ((G.native H false).search 1).event=some (1,correct) ∧
      (1/5:ℝ) ≤ G.x 1 correct ∧ (∀ i,i≠correct → ¬ (1/5:ℝ) ≤ G.x 1 i) := by
  have hs := computational_unit_scores P G hdata hχ correct hnoise hforeground
    hbackground hinitial false
  refine ⟨native_next_command P G hreads hpause H hH start correct hfirst ?_ ?_,hs.2.2⟩
  · rw [hreads]
    exact hs.1
  · rw [hreads]
    exact hs.2.1

end
end MindFormal.Logic.L82.Paper

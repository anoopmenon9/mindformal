import MindFormal.Example.UnconfinedLearning.AttentionExcursions
import MindFormal.Chapters.Ch02.UnconfinedActionRate.Native
set_option linter.style.header false

/-! Eligible release turns excursions of the original activity into
arbitrarily late actual IV records, with the original pulse and pauses. -/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem attention_qualified (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ)
    (hx : (6 / 5 : ℝ) < mindActivity ((global ε hε G hG ω).state t) 0) :
    0 ≤ (global ε hε G hG ω).reads.guards true
      ((global ε hε G hG ω).realPath t) 0 := by
  change 0 ≤ min (mindActivity ((global ε hε G hG ω).state t) 0 - 0)
    (mindActivity ((global ε hε G hG ω).state t) 0 +
      (Real.tanh (mindValue ((global ε hε G hG ω).state t) 0 0 ()) +
        Real.tanh (mindValue ((global ε hε G hG ω).state t) 0 1 ())) / 10 - 1)
  exact le_min (by linarith) (by
    linarith [Real.neg_one_lt_tanh (mindValue ((global ε hε G hG ω).state t) 0 0 ()),
      Real.neg_one_lt_tanh (mindValue ((global ε hε G hG ω).state t) 0 1 ())])

/-- A qualified time after R+rho forces an actual native event at or after
R. Releases are derived from prior records, including terminal deferral. -/
theorem native_attention_after (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (R t : ℝ) (hR : 0 ≤ R)
    (ht : R + 1 ≤ t)
    (hq : 0 ≤ (global ε hε G hG ω).reads.guards true
      ((global ε hε G hG ω).realPath t) 0) :
    ∃ j u i, R ≤ u ∧ (global ε hε G hG ω).event true j = some (u,i) := by
  let D := global ε hε G hG ω
  let H : ℝ≥0 := NNReal.mk t (by linarith)
  let S := D.native H true
  have hget (j : ℕ) (u : ℝ) (i : Fin 1) (he : (S.search j).event = some (u,i)) :
      D.event true j = some (u,i) := by
    rw [physicalGlobal_native_event, physicalGlobal_event_eq] at he
    exact ((censorNativeEvent_some _ _ _).mp he).1
  by_contra hn
  have hb : ∀ j, ∃ u i, (S.search j).event = some (u,i) ∧ u < R := by
    intro j
    induction j with
    | zero =>
      obtain ⟨u,i,he,_⟩ := native_qualified_by (S.search 0)
        ⟨by rw [S.initial_release]; linarith, le_rfl⟩ 0 hq
      exact ⟨u,i,he, lt_of_not_ge fun h ↦ hn ⟨0,u,i,h,hget 0 u i he⟩⟩
    | succ j ih =>
      obtain ⟨u,i,he,hu⟩ := ih
      have hrel := S.next_release j u i he
      have hp : S.release (j+1) ≤ t := by
        rw [hrel]
        change u+1 ≤ t
        linarith
      obtain ⟨v,k,hv,_⟩ := native_qualified_by (S.search (j+1)) ⟨hp,le_rfl⟩ 0 hq
      exact ⟨v,k,hv,lt_of_not_ge fun h ↦ hn ⟨j+1,v,k,h,hget (j+1) v k hv⟩⟩
  obtain ⟨u,i,he,_⟩ := hb (⌊t / D.pause true⌋₊+1)
  have hc := native_event_index_cap S he
  change ⌊t / D.pause true⌋₊+1 ≤ ⌊t / D.pause true⌋₊ at hc
  omega

/-- Almost surely, original IV attention recurs after every real deadline.
This states recurrence of native records, not of an auxiliary clock. -/
theorem ae_native_attention (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ R : ℝ, ∃ j t i, R ≤ t ∧
      (global ε hε G hG ω).event true j = some (t,i) := by
  filter_upwards [ae_late_activity ε hε G hG] with ω hω
  intro R
  obtain ⟨t,ht,_,hx⟩ := hω (max R 0+1)
  obtain ⟨j,u,i,hu,he⟩ := native_attention_after ε hε G hG ω (max R 0) t
    (le_max_right _ _) ht (attention_qualified ε hε G hG ω t hx)
  exact ⟨j,u,i,(le_max_left _ _).trans hu,he⟩

end
end MindFormal.UnconfinedLearning

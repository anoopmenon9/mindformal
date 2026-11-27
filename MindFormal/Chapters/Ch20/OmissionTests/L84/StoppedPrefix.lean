import MindFormal.Chapters.Ch20.OmissionTests.L84.StoppedTailClosure

set_option linter.style.header false

/-! The stopping member of the actual common program at its closed
time-three cut. Its new instruction at that endpoint changes no carried
state; retention follows from the left prefix and continuity. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem stopped_paired_prefix (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) {b : ℝ}
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15)
    (hb : b ≤ 1 / 10 ^ 60)
    (hinput : ∀ u ∈ Icc (0 : ℝ) 3, G.input u = pairedInput false u)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) 3, ∀ j, |G.driver u.toNNReal j| ≤ b) :
    (∀ i j, |mindRelation (G.state 3) i j-mindRelation omissionStart i j| ≤ 1/100) ∧
    (∀ i : Fin 6, i ≠ 4 → G.x 3 i ≤ 1/100000) := by
  have hpre (s : ℝ) (hs : s ∈ Ico instructionWindow 3) :=
    stopped_tail_closed hν hlam noise G hdata hstart hs.1 hs.2.le hνlarge hLam hb
      (fun u hu ↦ by
        rw [hinput u ⟨hu.1,hu.2.trans hs.2.le⟩]
        simp [pairedInput,hu.2.trans_lt hs.2])
      (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hs.2.le⟩ j) s ⟨hs.1,le_rfl⟩
  have hT3 : instructionWindow < 3 :=
    instruction_tail_order.2.1.trans instruction_tail_order.2.2
  have hend : (3:ℝ) ∈ closure (Ico instructionWindow 3) := by
    rw [closure_Ico hT3.ne]
    exact ⟨hT3.le,le_rfl⟩
  have hc := G.state.continuous
  constructor
  · intro i j
    let C : Set ℝ := {u | |mindRelation (G.state u) i j-mindRelation omissionStart i j| ≤ 1/100}
    have hC : IsClosed C := by
      apply isClosed_le _ continuous_const
      unfold mindRelation
      fun_prop
    have hsub : Ico instructionWindow 3 ⊆ C := fun s hs ↦ (hpre s hs).1 i j |>.le
    exact closure_minimal hsub hC hend
  · intro i hi
    let C : Set ℝ := {u | G.x u i ≤ 1/100000}
    have hC : IsClosed C := by
      apply isClosed_le _ continuous_const
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    have hsub : Ico instructionWindow 3 ⊆ C := fun s hs ↦ (hpre s hs).2 i hi |>.le
    exact closure_minimal hsub hC hend

/-- The desired large route is actually carried to the shared cut in
the stopping world; the unused route keeps its own narrow band. -/
theorem stopped_paired_links (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) {b : ℝ}
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15)
    (hb : b ≤ 1 / 10 ^ 60)
    (hinput : ∀ u ∈ Icc (0 : ℝ) 3, G.input u = pairedInput false u)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) 3, ∀ j, |G.driver u.toNNReal j| ≤ b) :
    9999 < G.W 3 0 2 ∧ G.W 3 0 2 < 10001 ∧
      3999 < G.W 3 1 3 ∧ G.W 3 1 3 < 4001 := by
  have h := (stopped_paired_prefix hν hlam noise G hdata hstart hνlarge hLam hb hinput hnoise).1
  have hc := h 0 2
  have ha := h 1 3
  norm_num [omissionStart,exposureState,mindRelation] at hc ha
  change 9999 < mindRelation (G.state 3) 0 2 ∧
    mindRelation (G.state 3) 0 2 < 10001 ∧
    3999 < mindRelation (G.state 3) 1 3 ∧ mindRelation (G.state 3) 1 3 < 4001
  unfold mindRelation
  rcases abs_le.mp hc with ⟨hc0,hc1⟩
  rcases abs_le.mp ha with ⟨ha0,ha1⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end
end MindFormal.OmissionTests.L84

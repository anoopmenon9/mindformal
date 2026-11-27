import MindFormal.Chapters.Ch14.LotteryRepresentation.Tests
set_option linter.style.header false

namespace MindFormal.LotteryRepresentation
noncomputable section
open Set
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A two-consequence fixed design with genuine strict consequence
information and both value anchors satisfies the exact inequality test. -/
theorem objective_case :
    ∃ u : Fin 2 → ℝ,
      restrictions (fun c d : Fin 2 ↦ d.val < c.val)
        ({(0,0),(1,1)} : Set (Fin 2 × ℝ)) (some 1) (some 0) u ∧
      (∀ j : Fin 2, FiniteDecision.mean (RevealedChoice.pureLottery j) u ≤
        FiniteDecision.mean (RevealedChoice.pureLottery 1) u) ∧
      (∀ j : Fin 2, j < 1 → FiniteDecision.mean (RevealedChoice.pureLottery j) u <
        FiniteDecision.mean (RevealedChoice.pureLottery 1) u) := by
  refine ⟨fun c ↦ c.val,?_,?_,?_⟩
  · refine ⟨fun c d h ↦ by simpa using (Nat.cast_lt.mpr h : (d.val : ℝ) < c.val),
      ?_,?_,?_⟩
    · intro c z h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
    · intro b hb c
      cases Option.some.inj hb
      fin_cases c <;> norm_num
    · intro w hw c
      cases Option.some.inj hw
      simp
  · intro j
    simp only [RevealedChoice.mean_pure]
    fin_cases j <;> norm_num
  · intro j hj
    simp only [RevealedChoice.mean_pure]
    exact_mod_cast hj

/-- A middle consequence is calibrated by the complete lottery domain,
including a genuine interior best/worst mixture; no indifference is supplied. -/
theorem calibration_case :
    ∃ p : Fin 3 → ℝ, (∀ c, p c ∈ Icc (0 : ℝ) 1) ∧ p 1 = 1/2 ∧ ∀ c,
      FiniteDecision.mean (RevealedChoice.pureLottery c) (fun i : Fin 3 ↦ (i.val : ℝ)) =
        FiniteDecision.mean (RevealedChoice.anchorLottery 2 0 (p c))
          (fun i : Fin 3 ↦ (i.val : ℝ)) := by
  obtain ⟨p,hp,hi⟩ := anchor_calibration (fun i : Fin 3 ↦ (i.val : ℝ))
    (fun p q ↦ FiniteDecision.mean p (fun i ↦ (i.val : ℝ)) ≤
      FiniteDecision.mean q (fun i ↦ (i.val : ℝ))) 2 0 (fun _ _ _ _ ↦ Iff.rfl)
    (fun c ↦ by fin_cases c <;> norm_num) (by norm_num)
  have he (c) := le_antisymm (hi c).1 (hi c).2
  refine ⟨p,hp,?_,he⟩
  have h := he 1
  simp only [RevealedChoice.mean_pure,RevealedChoice.mean_anchor] at h
  norm_num at h
  linarith

end
end MindFormal.LotteryRepresentation

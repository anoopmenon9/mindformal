import MindFormal.Example.ReasoningPreparations.OddBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set MindFormal.TaskPreparations
open scoped BigOperators NNReal

/-! Complete coefficient estimates for the fifteen-content odd-number bank.
The older ten-content bound does not cover this bank. -/
theorem odd_coefficients {core : ℕ} (hN : core + 2 ≤ 15)
    (W : Fin (core + 2) → Fin (core + 2) → ℚ)
    (x r : Fin (core + 2) → ℚ) (bar pause : ℚ)
    (outputs : Fin (core + 2) → Bool)
    (hD : (data core W 0 x r tinyQ (2 * tinyQ) bar pause outputs).Admissible)
    (s : MindState (Fin (core + 2)) 2 Unit Unit) (u q : Fin (core + 2) → ℝ)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 2)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 2)
    (hW : ∀ i j, |mindRelation s i j| ≤ 100)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 2)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 100) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (hrew : ∀ b,
      |(mind (data core W 0 x r tinyQ (2 * tinyQ) bar pause outputs) hD).drift.reward u b| ≤ 2) :
    (∀ i j, |assembledDrift
      (mind (data core W 0 x r tinyQ (2*tinyQ) bar pause outputs) hD).drift u q s
        (.inl (i,j))| ≤ 7000*tiny) ∧
    (∀ i b, |assembledDrift
      (mind (data core W 0 x r tinyQ (2*tinyQ) bar pause outputs) hD).drift u q s
        (.inr (.inr (.inl (i,b,()))))| ≤ 260*tiny) := by
  let D := data core W 0 x r tinyQ (2*tinyQ) bar pause outputs
  let d := (mind D hD).drift
  have htiny := tiny_pos
  have hp (i) : d.presence (mindTrace s i) = mindTrace s i () :=
    table_presence W 0 x r tinyQ (2*tinyQ) bar pause outputs hD _
  have hpa (i) : |d.presence (mindTrace s i)| ≤ 2 := by
    rw [hp, abs_of_nonneg (hr i).1]
    exact (hr i).2
  have hdp (i) : d.presenceDerivative (mindTrace s i) () = 1 :=
    table_derivative W 0 x r tinyQ (2*tinyQ) bar pause outputs hD _
      (fun l ↦ by cases l; exact (hr i).1)
  have ha (i) : |mindActivity s i| ≤ 2 := by
    rw [abs_of_nonneg (hx i).1]
    exact (hx i).2
  have hδ (b) : |assembledResidual d u s () b| < 65 :=
    odd_residual_bound hN d s u hp hdp tinyQ_cast (by norm_num [d, mind, D,
      EquationInstance.drift, RationalMind.toInstance, data]) hx hr hv hrew b
  have hgain : |d.gain (fun a b ↦ |assembledResidual d u s a b|)| ≤ 2*tiny := by
    have hg := gain_bounds (fun a b ↦ |assembledResidual d u s a b|)
      (fun _ _ ↦ abs_nonneg _)
    change |PageFamily.gain tiny (fun a b ↦ |assembledResidual d u s a b|)| ≤ 2*tiny
    rw [abs_of_pos (htiny.trans_le hg.1)]
    exact hg.2.le
  have hd (i) : |d.drive (u i) (q i) (mindValue s i)| ≤ 101 := by
    have h := drive_bounds (hu i).1 (hq i) (mindValue s i)
    change |drive (u i) (q i) (mindValue s i)| ≤ _
    rw [abs_of_nonneg ((hu i).1.trans h.1)]
    have he : 201*tiny < 1 := by norm_num [tiny]
    nlinarith [(hu i).2]
  refine ⟨fun i j ↦ (odd_relation_bound hN d s u q ?_ hpa ha hW hd hgain i j).le, ?_⟩
  · norm_num [d, mind, D, EquationInstance.drift, RationalMind.toInstance, data]
  · intro i b
    apply odd_value_bound d s u q hpa _ _ (fun b ↦ (hδ b).le) i b
    · intro b
      fin_cases b <;>
        norm_num [d, mind, D, EquationInstance.drift, RationalMind.toInstance, data,
          tinyQ_cast, abs_of_pos htiny, abs_mul]
      linarith
    · intro z b
      exact table_response W 0 x r tinyQ (2*tinyQ) bar pause outputs hD z b

end
end MindFormal.ReasoningPreparations

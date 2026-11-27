import MindFormal.Run.A640ImaginedGoal.Matched
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set

/-- The writer sign follows from actual primitive admission and a physical
matched state, without assuming the wanted writer inequality. No noise
restriction is imposed on the admitted instance. -/
theorem admitted_matched {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (F : (Fin n → T → ℝ) → ℝ) (hF : ∀ v, 0 ≤ F v)
    {a b : ℝ} (hab : a ≤ b) (u : Fin N → ℝ)
    (s : PhysicalState N n T Λ) (i : Fin N) :
    MatchedState I.drift F a b u s.val i ∧
    ∀ j, assembledDrift (pulseData I.drift F a) u (onlyPulse i) s.val (.inl (i, j)) ≤
      assembledDrift (pulseData I.drift F b) u (onlyPulse i) s.val (.inl (i, j)) := by
  refine ⟨matched_state I.drift F hF hab u s.val i, ?_⟩
  intro j
  apply sub_nonneg.mp
  apply corrective_nonnegative I.drift F hF hab u s.val i j
  · exact (hI.gain_positive _ (fun t k ↦ abs_nonneg _)).le
  · exact hI.binding_lt_one.le
  · exact hI.presence_nonnegative _ (fun l ↦ s.property.2 j l)

end
end MindFormal.A640ImaginedGoal

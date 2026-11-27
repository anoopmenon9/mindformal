import MindFormal.Run.A640ImaginedGoal.Admitted
import MindTag
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section

/-- 19.68.2; L644. P: any admitted finite original-source instance and a
physical matched state, the declared nonnegative value-size function, and
ordered pulse strengths. H: only the selected content is pulsed, as in MS5.1.
C: direct support, the self-including pool fractions and rectified targets
have exactly the stated increments and weak signs. Subtraction retains both
II terms and derives nonnegative incoming corrective change from admission.
Other receiver rows, III and D4 have identical instantaneous coefficients;
their later trajectories are not identified. Gain reads the same complete
residual at this matched state. No constant-noise restriction is imposed. -/
@[clause "19.68" 2]
theorem result_19_68_2_L644 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (F : (Fin n → T → ℝ) → ℝ) (hF : ∀ v, 0 ≤ F v)
    {a b : ℝ} (hab : a ≤ b) (u : Fin N → ℝ)
    (s : PhysicalState N n T Λ) (i : Fin N) :
    MatchedState I.drift F a b u s.val i ∧
    ∀ j, assembledDrift (pulseData I.drift F a) u (onlyPulse i) s.val (.inl (i, j)) ≤
      assembledDrift (pulseData I.drift F b) u (onlyPulse i) s.val (.inl (i, j)) :=
  admitted_matched I hI F hF hab u s i

end
end MindFormal.A640ImaginedGoal

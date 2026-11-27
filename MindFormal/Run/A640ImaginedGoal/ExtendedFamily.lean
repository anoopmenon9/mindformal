import MindFormal.Run.A640ImaginedGoal.Family
import MindFormal.Equations.PhysicalCoefficientRegularity
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section

/-- The actual global construction uses the checked physical-domain
extension. Its zero-pulse coefficients also coincide for the two strengths,
including off the physical domain in the auxiliary local equations. -/
theorem extended_unfocused {C V Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
    (d : MindDriftData C n V Λ) (F : (Fin n → V → ℝ) → ℝ)
    (a b : ℝ) (u : C → ℝ) (s : MindState C n V Λ) :
    assembledDrift (extendMindData (pulseData d F a)) u 0 s =
      assembledDrift (extendMindData (pulseData d F b)) u 0 s := by
  have hd (i : C) :
      (extendMindData (pulseData d F a)).drive (u i) 0 (mindValue s i) =
        (extendMindData (pulseData d F b)).drive (u i) 0 (mindValue s i) := by
    simp [extendMindData, pulseData, extendedDrive, modeWeight]
  have hi : assembledInputs (extendMindData (pulseData d F a)) u 0 s =
      assembledInputs (extendMindData (pulseData d F b)) u 0 s := by
    funext i
    dsimp only [assembledInputs, rawInput, Pi.zero_apply]
    rw [hd]
    rfl
  funext c
  rcases c with ij | (i | (ikt | il))
  · simp only [assembledDrift, Sum.elim_inl, Pi.zero_apply]
    rw [hd]
    rfl
  · change d.activity.ν * (normalizedTarget d.activity.σ d.activity.g
        (assembledInputs (extendMindData (pulseData d F a)) u 0 s) i - mindActivity s i) = _
    rw [hi]
    rfl
  · rfl
  · rfl

end
end MindFormal.A640ImaginedGoal

import MindTag
import MindFormal.Tools.A630EncounterLaws.UncoupledTrace

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Matrix

/-- OM2 section 6's precise smooth autonomous strategy-profile ODE
obstruction. The cyclic mismatch family has the unique stated interior
equilibrium. Universal equilibrium vanishing and informational
uncoupledness force every own diagonal derivative, hence the trace, to
zero. The Jacobian cannot have all eigenvalues with negative real part.
This statement is restricted to that ODE and makes no reduction claim
for a native process with hidden state, clocks or positive innovations. -/
@[clause "19.15" 20]
theorem result_19_15_20_L631 (F : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (vanishes : ∀ v : Fin 3 → ℝ, (∀ i, 0 < v i) →
      ∀ i, F i (v i) (mismatchEquilibrium v)=0)
    (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) :
    let J : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦
      ((deriv (fun t ↦ F i (v i) (Function.update (mismatchEquilibrium v) j t))
        (mismatchEquilibrium v j):ℝ):ℂ)
    (∀ p, mismatchNash v p ↔ p=mismatchEquilibrium v) ∧
      (∀ i, J i i=0) ∧ J.trace=0 ∧ ¬ ∀ z ∈ J.charpoly.roots, z.re < 0 := by
  let J : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦
    ((deriv (fun t ↦ F i (v i) (Function.update (mismatchEquilibrium v) j t))
      (mismatchEquilibrium v j):ℝ):ℂ)
  have hd (i : Fin 3) : J i i=0 := by
    dsimp only [J]
    exact_mod_cast uncoupled_diagonal F vanishes v hv i
  have ht : J.trace=0 := by simp [Matrix.trace,hd]
  exact ⟨mismatch_unique v hv,hd,ht,zero_trace_not_stable J ht⟩

end
end MindFormal.A630EncounterLaws

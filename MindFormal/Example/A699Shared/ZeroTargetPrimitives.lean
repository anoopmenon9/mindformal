import MindFormal.Example.A641Awareness.ZeroTargets
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.ZeroTargetWitness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

abbrev Parameters := A641Awareness.ZeroTargets.Parameters
abbrev Coord := A641Awareness.ZeroTargets.Coord

/-- The source's exact `σ=100`, `g=1/10` bounded-transform instance.
The installed full writer family supplies unequal positive value rates,
nonconstant gain, native focus, and causal action returns. -/
def mind (P : Parameters) : EquationInstance 1 2 Unit Unit Coord :=
  { A641Awareness.ZeroTargets.mind P with
    activity := ⟨P.rate, 100, 1 / 10, P.rate_pos, by norm_num, by norm_num, by norm_num⟩ }

theorem admission (P : Parameters) : InstanceAdmission (mind P) := by
  let h := A641Awareness.ZeroTargets.admission P
  exact { h with regular := { h.regular with transform := h.regular.transform } }

/-- Every transformed share is below `1/101`, for every signed learned
state and every input/mode. This is a global algebraic enclosure and does
not stop, freeze, or remove any of the writers. -/
theorem bounded_share {C : Type*} [Fintype C] (J : C → ℝ)
    (hJ : ∀ j, 0 ≤ J j ∧ J j < 1) (i : C) : J i / pool 100 J < 1 / 101 := by
  classical
  have hs : J i ≤ ∑ j, J j :=
    Finset.single_le_sum (fun j _ ↦ (hJ j).1) (Finset.mem_univ i)
  have hp : 0 < pool 100 J := pool_pos _ _ (by norm_num) (fun j ↦ (hJ j).1)
  apply (div_lt_iff₀ hp).mpr
  dsimp only [pool]
  nlinarith [(hJ i).2]

theorem target_zero (P : Parameters) (u q : Fin 1 → ℝ)
    (z : MindState (Fin 1) 2 Unit Unit) (i : Fin 1) :
    normalizedTarget (mind P).activity.σ (mind P).activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift) u q z) i = 0 := by
  let J := assembledInputs (canonicalPresenceData (mind P).drift) u q z
  have hJ (j : Fin 1) : 0 ≤ J j ∧ J j < 1 :=
    Saturation.ratio_bounds (le_max_right _ _)
  have hs := bounded_share J hJ i
  exact max_eq_right (by change J i / pool 100 J - 1 / 10 ≤ 0; linarith)

end
end MindFormal.A699Shared.ZeroTargetWitness

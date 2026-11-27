import MindFormal.Example.RetellingSeparation.Experiment
set_option linter.style.header false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section

/-- The receiver comparison changes four prepared links to 7/7. The
instance, all other state coordinates, and both released clocks are shared. -/
def initialRelation (i j : Contents) : ℝ :=
  if (i = original ∨ i = replacement) ∧ (j = cue ∨ j = source) then 7
  else if (i=highOne ∨ i=highTwo) ∧ j=event then 1
  else if (i=lowOne ∨ i=lowTwo) ∧ j=rival then 1
  else if (i=highOne ∨ i=lowOne) ∧ j=promptOne then 3
  else if (i=highTwo ∨ i=lowTwo) ∧ j=promptTwo then 3 else 0

def preparedState : MindState Contents 1 Unit Unit :=
  fun c ↦ match c with
  | .inl (i,j) => initialRelation i j
  | .inr (.inl i) => initialActivity i
  | .inr (.inr (.inl (i,_,_))) => initialValue i
  | .inr (.inr (.inr (i,_))) => initialTrace i

theorem preparedState_physical : PhysicalMindState preparedState := by
  constructor
  · intro i
    exact MindFormal.RetellingSeparation.preparedState_physical.1 i
  · intro i l
    exact MindFormal.RetellingSeparation.preparedState_physical.2 i l

def preparation : PhysicalState 15 1 Unit Unit := ⟨preparedState,preparedState_physical⟩

end
end MindFormal.RetellingSeparation.Symmetric

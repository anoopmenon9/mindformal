import MindFormal.Example.A617PaperConsumers.LocalComparisons
import MindFormal.Chapters.Ch11.A617PaperConsumers.Writers

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

omit [Fintype T] [Fintype J] in
/-- CO1.11 compares the full actual instantaneous coefficients. Matching
presences, activities and the complete row is explicit; deliveries, values,
gain and focus may differ. This gives no later trajectory order. -/
theorem write_comparison (I : EquationInstance N n T Λ J)
    (u₀ u₁ q₀ q₁ : Fin N → ℝ) (s₀ s₁ : MindState (Fin N) n T Λ)
    (hx : ∀ i, mindActivity s₁ i = mindActivity s₀ i)
    (hW : ∀ i j, mindRelation s₁ i j = mindRelation s₀ i j)
    (hC : ∀ j, I.presence (mindTrace s₁ j) = I.presence (mindTrace s₀ j))
    (i j : Fin N) :
    assembledDrift I.drift u₁ q₁ s₁ (.inl (i, j)) -
        assembledDrift I.drift u₀ q₀ s₀ (.inl (i, j)) =
      (currentGain I.drift u₁ s₁ - currentGain I.drift u₀ s₀) *
        structuralBracket I.drift u₀ q₀ s₀ i j +
      currentGain I.drift u₁ s₁ * (1 - I.β) * I.presence (mindTrace s₀ j) *
        (I.drive (u₁ i) (q₁ i) (mindValue s₁ i) - I.drive (u₀ i) (q₀ i) (mindValue s₀ i)) := by
  rw [relation_drift_eq, relation_drift_eq]
  simp only [structuralBracket, EquationInstance.drift, hx, hW, hC]
  ring

/-- 25.2.10. P: admitted moving-vector/gain dynamics, including original
positive independent innovations, ordinary physical starts, native reads
and live IV/V clocks. C: an explicit admissible delivery increase at the
same start changes the complete link drift from -1/20 to -1/12, while
delivering both elements and retaining unequal element learning rates.
CO1.11 supplies the general matched-snapshot identity. Therefore the
acquisition conditions cannot imply a universal nonnegative reward effect
on signed learning; subsequent success requires the full part-5 test. -/
@[clause "25.2" 10]
theorem result_25_2_10_L622 :
    InstanceAdmission LocalComparisons.mind ∧
    LocalComparisons.mind.η 0 ≠ LocalComparisons.mind.η 1 ∧
    (∀ b, 0 < assembledResidual LocalComparisons.mind.drift
      (LocalComparisons.deliveryInput 1) LocalComparisons.writeState () b) ∧
    assembledDrift LocalComparisons.mind.drift (LocalComparisons.deliveryInput 0) 0
      LocalComparisons.writeState (.inl (1, 0)) = -1 / 20 ∧
    assembledDrift LocalComparisons.mind.drift (LocalComparisons.deliveryInput 1) 0
      LocalComparisons.writeState (.inl (1, 0)) = -1 / 12 ∧
    assembledDrift LocalComparisons.mind.drift (LocalComparisons.deliveryInput 1) 0
      LocalComparisons.writeState (.inl (1, 0)) <
    assembledDrift LocalComparisons.mind.drift (LocalComparisons.deliveryInput 0) 0
      LocalComparisons.writeState (.inl (1, 0)) :=
  ⟨LocalComparisons.admitted, LocalComparisons.reward_destructive⟩

/-- 25.2.11. P: the same admitted family and physical start; actual IV
qualification of the rival is checked in both activity and Y. C: the
complete-pool desired target strictly falls on attending that rival.
This admissible onset defeats a universal beneficial attention sign,
while the general native pulse identity retains all unchanged rival
shares and both writers. No ordering of later full trajectories follows
from the instantaneous favorable sign in an attended receiver's row. -/
@[clause "25.2" 11]
theorem result_25_2_11_L622 :
    InstanceAdmission LocalComparisons.mind ∧
    LocalComparisons.mind.reads.awarenessBar ≤ mindActivity LocalComparisons.focusState 0 ∧
    LocalComparisons.mind.reads.attentionBar ≤ LocalComparisons.mind.reads.attention
      (physicalReadState 0 LocalComparisons.focusStart) ∧
    normalizedTarget LocalComparisons.mind.activity.σ LocalComparisons.mind.activity.g
      (assembledInputs LocalComparisons.mind.drift LocalComparisons.focusInput
        (Function.update 0 0 1) LocalComparisons.focusState) 1 <
    normalizedTarget LocalComparisons.mind.activity.σ LocalComparisons.mind.activity.g
      (assembledInputs LocalComparisons.mind.drift LocalComparisons.focusInput 0
        LocalComparisons.focusState) 1 :=
  ⟨LocalComparisons.admitted, LocalComparisons.rival_focus_destructive⟩

end
end MindFormal.A617PaperConsumers

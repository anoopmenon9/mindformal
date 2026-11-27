import MindFormal.Equations.CompanionFoundations.Coefficients

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open scoped BigOperators

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- A primary return is a function of the declared primary ports alone.
Holding these ports fixed holds the entire shared TD residual fixed, with
all horizon, trace-change and discount terms retained. -/
theorem primary_residual (I : EquationInstance N n T Λ J)
    (u₀ u₁ : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (same : ∀ i ∈ I.primary, u₀ i = u₁ i) :
    I.drift.reward u₀ = I.drift.reward u₁ ∧
      assembledResidual I.drift u₀ s = assembledResidual I.drift u₁ s := by
  have hr : I.drift.reward u₀ = I.drift.reward u₁ := by
    rw [instance_reward_primary, instance_reward_primary]
    congr 1
    funext i
    exact same i.val i.property
  refine ⟨hr, ?_⟩
  funext a b
  have h := CompanionFoundations.source_residual_difference I.drift u₀ u₁ s a b
  rw [hr, sub_self] at h
  exact (sub_eq_zero.mp h).symm

variable [Fintype T] [Fintype J]

/-- No declared monetary annotation occurs in the primary-delivery map.
Zero actual primary input gives zero primary delivery, rather than an
automatic zero of the full TD residual. -/
theorem primary_zero (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u : Fin N → ℝ) (ports : ∀ i ∈ I.primary, u i = 0) :
    I.drift.reward u = 0 := by
  rw [instance_reward_primary]
  have he : (fun i : {i // i ∈ I.primary} ↦ u i.val) = 0 := by
    funext i
    exact ports i.val i.property
  rw [he, hI.delivery_zero]

/-- Held-state binary attention comparison, including an unsensed receiver.
The complete II writer retains both receiver drive error and binding. Only
the attention difference cancels binding; no activity or learning path is
held fixed by the equations. -/
theorem unsensed_attention (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (s : MindState (Fin N) n T Λ) (u : Fin N → ℝ) (i j : Fin N)
    (unsensed : i ∉ I.sensed) (off : ∀ k ∉ I.sensed, u k = 0) :
    I.drive (u i) 0 (mindValue s i) < I.drive (u i) 1 (mindValue s i) ∧
      assembledDrift I.drift u (fun _ ↦ 1) s (.inl (i,j)) -
        assembledDrift I.drift u (fun _ ↦ 0) s (.inl (i,j)) =
      (1-I.β) * I.presence (mindTrace s j) * CompanionFoundations.gain I.drift u s *
        (I.drive 0 1 (mindValue s i) - I.drive 0 0 (mindValue s i)) := by
  have hui : u i = 0 := off i unsensed
  constructor
  · rw [hui]
    exact hI.drive_attended 0 le_rfl _
  · rw [CompanionFoundations.attention_relation_difference]
    simp only [CompanionFoundations.drive, EquationInstance.drift, hui]

end
end MindFormal.CompanionTransactions

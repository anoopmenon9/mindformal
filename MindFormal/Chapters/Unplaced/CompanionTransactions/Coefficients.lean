import MindFormal.Equations.CompanionTransactions.Coefficients
import MindFormal.Example.CompanionFoundations.Corners
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section

/-- 17.3.3. Exact receiver prediction cancels only receiver drive error
in II. The remaining binding writer is displayed for every held state.
The admitted positive-loading corner has exact prediction and writer 1/2;
it is a coefficient witness, not a quiet native trajectory. -/
@[clause "17.3" 3]
theorem result_17_3_3 :
    (∀ {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
      (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ) (i j : C),
      CompanionFoundations.drive d u q s i = CompanionFoundations.prediction s i →
      assembledDrift d u q s (.inl (i,j)) =
        CompanionFoundations.gain d u s * d.β * mindActivity s i *
          (d.presence (mindTrace s j) - mindRelation s i j)) ∧
    InstanceAdmission CompanionFoundations.cornerInstance ∧
    PhysicalMindState CompanionFoundations.cornerState ∧
    CompanionFoundations.drive CompanionFoundations.cornerInstance.drift
      (fun _ ↦ 0) (fun _ ↦ 0) CompanionFoundations.cornerState 0 =
      CompanionFoundations.prediction CompanionFoundations.cornerState 0 ∧
    assembledDrift CompanionFoundations.cornerInstance.drift (fun _ ↦ 0) (fun _ ↦ 0)
      CompanionFoundations.cornerState (.inl (0,0)) = 1/2 := by
  exact ⟨fun _ _ _ _ _ _ ↦ CompanionFoundations.zero_receiver_error _ _ _ _ _ _,
    CompanionFoundations.corner_admission, CompanionFoundations.corner_physical,
    CompanionFoundations.corner_zero_error_write⟩

/-- 17.4.2. Every instance's actual primary restriction determines its
delivery. Equal primary ports give equal full TD residual at a held state;
zero primary ports give zero primary return. No monetary/truth label is
an extra reward argument. Other sensed returns may still change I/II. -/
@[clause "17.4" 2]
theorem result_17_4_2 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u₀ u₁ : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (same : ∀ i ∈ I.primary, u₀ i = u₁ i)
    (zero : ∀ i ∈ I.primary, u₀ i = 0) :
    I.drift.reward u₀ = I.drift.reward u₁ ∧
      assembledResidual I.drift u₀ s = assembledResidual I.drift u₁ s ∧
      I.drift.reward u₀ = 0 :=
  ⟨(primary_residual I u₀ u₁ s same).1,
    (primary_residual I u₀ u₁ s same).2, primary_zero I hI u₀ zero⟩

/-- 18.5.5. At an unsensed receiver the legal input is zero. Binary
native attention still strictly raises receiver drive, and the held-state
difference of complete II writers includes that error term with its actual
presence, binding and shared-gain coefficients. -/
@[clause "18.5" 5]
theorem result_18_5_5 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (s : MindState (Fin N) n T Λ) (u : Fin N → ℝ) (i j : Fin N)
    (unsensed : i ∉ I.sensed) (off : ∀ k ∉ I.sensed, u k = 0) :
    I.drive (u i) 0 (mindValue s i) < I.drive (u i) 1 (mindValue s i) ∧
      assembledDrift I.drift u (fun _ ↦ 1) s (.inl (i,j)) -
        assembledDrift I.drift u (fun _ ↦ 0) s (.inl (i,j)) =
      (1-I.β) * I.presence (mindTrace s j) * CompanionFoundations.gain I.drift u s *
        (I.drive 0 1 (mindValue s i) - I.drive 0 0 (mindValue s i)) :=
  unsensed_attention I hI s u i j unsensed off

end
end MindFormal.CompanionTransactions

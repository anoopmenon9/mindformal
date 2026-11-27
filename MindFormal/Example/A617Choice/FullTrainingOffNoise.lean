import MindFormal.Example.A617Choice.FullTrainingNoise

set_option linter.style.header false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open Set MeasureTheory A617Judgment
open scoped NNReal BigOperators
variable {d : ℕ}

def queryAllowance (offered : Fin (d + 3) → Prop) [DecidablePred offered]
    (bx boff bw bv : ℝ) : PageFamily.Coord (d + 3) → ℝ
  | .inl _ => bw
  | .inr (.inl i) => if offered i then bx else boff
  | .inr (.inr (.inl _)) => bv
  | .inr (.inr (.inr _)) => 1

def queryPrice (h : ℝ≥0) (offered : Fin (d + 3) → Prop) [DecidablePred offered]
    (bx boff bw bv : ℝ) (Γ : PageFamily.Coord (d + 3) → ℝ) : ℝ :=
  ∑ c, StateExperiment.conditionalRowPrice
    (queryAllowance offered bx boff bw bv c) (Γ c) h

/-- Offered rows retain their possibly non-small innovation. Off-menu
rows receive their separate excursion test in the same event and sum. -/
theorem query_noise_event {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω (d + 3) 2 Unit Unit J)
    (a h : ℝ≥0) (hh : 0 < h) (hah : a + h ≤ E.horizon)
    (offered : Fin (d + 3) → Prop) [DecidablePred offered]
    {bx boff bw bv : ℝ} (hbx : 0 < bx) (hboff : 0 < boff) (hbw : 0 < bw) (hbv : 0 < bv)
    (hle : boff ≤ bx) (Γ : PageFamily.Coord (d + 3) → ℝ)
    (hload : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω →
      ∀ s ∈ Ioc a (a + h), ∀ c, ∑ j, (E.ownLoading ω s c j) ^ 2 ≤ (Γ c) ^ 2) :
    ∃ A : Set Ω, MeasurableSet A ∧
      1 - queryPrice h offered bx boff bw bv Γ ≤ E.ground.μ.real A ∧
      ∀ ω ∈ A, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc (a : ℝ) (a + h), ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c - (E.supportHistory ω).driver a c| ≤
            TrainingFamily.trainingAllowance bx bw bv c) ∧
        ∀ t ∈ Icc (a : ℝ) (a + h), ∀ i, ¬offered i →
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i)) -
            (E.supportHistory ω).driver a (.inr (.inl i))| ≤ boff := by
  have hb (c : PageFamily.Coord (d + 3)) : 0 < queryAllowance offered bx boff bw bv c := by
    rcases c with c|(c|(c|c))
    · exact hbw
    · exact by dsimp [queryAllowance]; split_ifs <;> assumption
    · exact hbv
    · norm_num [queryAllowance]
  obtain ⟨A, hA, hμ, hn⟩ := native_phase_noise E a h hh hah
    (queryAllowance offered bx boff bw bv) Γ hb hload
  refine ⟨A, hA, hμ, ?_⟩
  intro ω hω
  have hh' := phase_bound_real (E.supportHistory ω).driver a h
    (queryAllowance offered bx boff bw bv) (hn ω hω).2
  refine ⟨(hn ω hω).1, ?_, ?_⟩
  · intro t ht c
    apply (hh' t ht c).trans
    rcases c with c|(c|(c|c))
    · exact le_rfl
    · dsimp [queryAllowance, TrainingFamily.trainingAllowance]
      split_ifs
      · exact le_rfl
      · exact hle
    · exact le_rfl
    · exact le_rfl
  · intro t ht i hi
    simpa only [queryAllowance, ite_eq_right hi] using hh' t ht (.inr (.inl i))

end
end MindFormal.A617Choice.FullTraining.Parameters

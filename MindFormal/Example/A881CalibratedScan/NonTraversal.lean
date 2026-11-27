import MindFormal.Example.CompanionNativeSupport.ReleaseClocks
import MindFormal.Example.CompanionNativeSupport.ReleaseDeadline

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open Set MeasureTheory A705SupportPrograms
open CompanionNativeSupport.ReleaseDeadline
open A617PaperConsumers.Formation (Billed billedRow)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An admitted original-noise counterexample. On a positive measurable
event the first two IV events inspect C twice; every other content is never
selected in the horizon. Both clocks, II/III/D4 and the causal world are the
installed native construction, rather than a label calendar. -/
theorem native_repeated_winner (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    InstanceAdmission (Shared.mind Shared.amplitude) ∧
    (∀ z : InstanceArguments 6 2 Unit Unit,
      (∀ i, 0 < (Shared.mind Shared.amplitude).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
      (∀ i j, 0 < (Shared.mind Shared.amplitude).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
      (∀ i b t, 0 < (Shared.mind Shared.amplitude).amplitude z
        (.inr (.inr (.inl (i, b, t)))) (.inr (.inr (.inl (i, b, t)))))) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < B.μ.real good ∧
      B.μ.real goodᶜ ≤ 567 / 10 ^ 6 ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
          |((experiment B hB).supportHistory ω).driver t.toNNReal (billedRow d)| ≤ radius) ∧
        ∀ race : Bool, ∃ t, 0 < t ∧ t ≤ 1 / 100 ∧
          ((((experiment B hB).supportHistory ω).native horizon race).search 0).event = some (t, 2) ∧
          ((((experiment B hB).supportHistory ω).native horizon race).search 1).event = some (t + 1 / 5, 2) ∧
          ∀ k, 2 ≤ k →
            ((((experiment B hB).supportHistory ω).native horizon race).search k).event = none := by
  classical
  let := B.probability
  refine ⟨Shared.admitted Shared.amplitude_pos, Shared.noise_positive Shared.amplitude_pos, ?_⟩
  obtain ⟨good, hm, hp, hg⟩ := native_pair_escape B B hB hB rfl
  have hmass : 0 < B.μ.real good := by
    have he := probReal_add_probReal_compl hm (μ := B.μ)
    linarith
  refine ⟨good, hm, hmass, hp, ?_⟩
  intro ω hω
  let R := (experiment B hB).supportHistory ω
  have hs : R.state 0 = A617PaperConsumers.Formation.start.val := by
    rw [physicalGlobal_state_zero]
    rfl
  have hu : ∀ t ∈ Icc (0 : ℝ) horizon, R.input t = cue := by
    intro t _
    change (if (experiment B hB).own.data.toPhysicalNoiseData.Good ω then cue else 0) = cue
    exact ite_eq_left (hg ω hω).1
  have hn : ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
      |R.driver t.toNNReal (billedRow d)| ≤ radius :=
    fun t ht d ↦ ((hg ω hω).2.2 t ht d).1
  refine ⟨hn, fun race ↦ ?_⟩
  exact cue_two_native_events R rfl hs rfl hu hn (fun c ↦ by
    change (Shared.mind Shared.amplitude).pause c = 1 / 5
    cases c <;> norm_num [Shared.mind, Shared.base, A617PaperConsumers.Formation.base,
      RationalMind.toInstance]) race

end
end MindFormal.A881CalibratedScan

import MindFormal.Chapters.Ch17.ConstantReadoutRecords
import MindFormal.Chapters.Ch17.ReplayCredit
import MindFormal.Chapters.Ch17.ReplayLoad
import MindFormal.Chapters.Ch17.ReplayPulse
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The source's one admitted obstruction, at arbitrary population size.
Its actual mark laws are stationary across releases, not its augmented state. -/
theorem constant_read_obstruction {A Ω : Type*} [DecidableEq A] [MeasurableSpace Ω]
    (E : A → StateExperiment Ω 2 2 Unit Unit Unit)
    (hI : ∀ a, (E a).mind = ConstantReadout.mind) :
    InstanceAdmission ConstantReadout.mind ∧
    ConstantReadout.mind.gain 0 < ConstantReadout.mind.gain (fun _ _ ↦ 1) ∧
    (∀ a ω (H : ℝ≥0) (j : ℕ), (j : ℝ) ≤ (H : ℝ) →
      (E a).supportRecord H false j ω = ((j : ℝ), Sum.inl 0)) ∧
    (∀ a ω (H : ℝ≥0) (j : ℕ), (j : ℝ) ≤ (H : ℝ) →
      ∃ i, (E a).supportRecord H true j ω = ((j : ℝ), Sum.inl i)) ∧
    (∀ a ω H j t, (E a).supportRecord H false j ω ≠ (t, Sum.inl 1)) ∧
    (∀ a (H : ℝ≥0) (j : ℕ), (j : ℝ) ≤ (H : ℝ) →
      (E a).ground.μ.map (fun ω ↦ ((E a).supportRecord H false j ω).2) =
        Measure.dirac (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Unit)) ∧
    ¬ FiniteDecision.BestReply ConstantReadout.played ConstantReadout.payoff ∧
    (∀ a : A, ConstantReadout.payoff (Function.update (fun _ : A ↦ (0 : Fin 2)) a 1 a) >
      ConstantReadout.payoff ((fun _ : A ↦ (0 : Fin 2)) a)) := by
  obtain ⟨ha,hg,hr,hf,hn,hb,hdev⟩ := ConstantReadout.obstruction E hI
  exact ⟨ha,hg,hr,hf,hn,fun a H j hj ↦ ConstantReadout.native_law (E a) (hI a) H j hj,
    hb,hdev⟩

open scoped BigOperators

/-- SA4 with reward's primary-channel restriction bound to the same
admitted instance that generates the complete noisy continuation. -/
theorem replay_secondary_credit {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (identity_response : ∀ z, E.mind.response z = z)
    (ell : T → Fin n → ℝ) (i j o : Fin N) {H : ℝ} (hH : 0 ≤ H)
    (hcue : IntervalIntegrable (Replay.cueDensity (E.supportHistory ω) ell i j o) volume 0 H)
    (hrest : IntervalIntegrable (Replay.restDensity (E.supportHistory ω) ell i j o) volume 0 H) :
    (Replay.values (E.supportHistory ω) ell i j H -
      Replay.values (E.supportHistory ω) ell i j 0 =
        (∫ t in (0 : ℝ)..H, Replay.cueDensity (E.supportHistory ω) ell i j o t) +
        (∫ t in (0 : ℝ)..H, Replay.restDensity (E.supportHistory ω) ell i j o t) +
        Transactions.ownershipNoise (E.supportHistory ω) ell i j H) ∧
    (o ∉ E.mind.primary → ∀ u amount,
      E.mind.drift.reward (Function.update u o amount) = E.mind.drift.reward u) := by
  exact ⟨Replay.secondary_credit _ identity_response ell i j o hH hcue hrest,
    fun ho u amount ↦ Replay.no_second_primary E.mind o ho u amount⟩

end
end MindFormal

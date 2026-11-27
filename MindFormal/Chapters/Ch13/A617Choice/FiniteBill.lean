import MindFormal.Example.A617Choice.FullTrainingFinal
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes FullTraining.Parameters
open scoped NNReal BigOperators
variable {d k : ℕ} {P : FullTraining.Parameters d} {cue : Fin k → Fin d}
  {reward : Fin 2 → Fin k → ℝ} {Q : Generator (Fin k)} {π : Fin k → ℝ} {T : ℝ≥0}
  {C : FullTraining.Parameters.TrainingCertificate P cue reward Q π T}
  (S : FullTraining.Parameters.ReadCertificate C)
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  (E : StateExperiment Ω (d + 3) 2 Unit Unit J)

/-- 16.12.12, RT1.12--15; ORDER L621. On any compatible admitted
continuing experiment, the primitive delivered finite-mark stream, both
unequal positive kind rates, arbitrary positive decay, full nonconstant
gain and every original Brownian row pay the complete training, blank
and query bill. The finite polynomial reference starts at zero and is
computed rather than asserted to be a mean. One joint measurable event
closes all signed slow caps, carries both banks and D4 without reset,
pays the full-pool target and both-bank score errors, retains the offered
query's same innovation, excludes unoffered native outputs, and proves
the original action clock eligible from the final quiet blank interval.
The raw input conditions hold for every chronological history, retaining
strict-past action returns. Loading caps allow input-dependent plateaus;
no constant-noise or desired-history/event/winner premise is introduced.
All cap, branch, pool and native margin tests remain the printed numerical
conditions. This is the conditional finite bill, not an exact OU passage law. -/
@[clause "16.12" 12]
theorem result_16_12_12_L621
    (hdata : ∀ ω, (E.supportHistory ω).data = P.data)
    (hstart : ∀ ω, (E.start.state ω).val = 0)
    (hir : Q.Irreducible) (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (sample : Ω → Clock.Space (Fin k → Fin k))
    (hmarginal : MeasurePreserving sample E.ground.μ (Clock.law q (Q.markLaw q hq hcap)))
    (hT : 0 < T) (hH : T + S.data.blank + S.data.query ≤ E.horizon)
    (K : ℕ) (hTK : (T : ℝ) < K) (initial : Fin k)
    (ub : Fin (d + 3) → ℝ) (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ S.data.Uq)
    (htrain : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ hist, ChronologicalHistory hist → strictPastInput E.world.world t hist ω ∈
        C.trainInputs (Clock.world (sample ω) K initial t))
    (hblank : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω →
      ∀ t ∈ Ioc (T : ℝ) (T + S.data.blank), ∀ hist, ChronologicalHistory hist →
        strictPastInput E.world.world t hist ω ∈ S.data.inputs 0)
    (hquery : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω →
      ∀ t ∈ Ioc ((T : ℝ) + S.data.blank) (T + S.data.blank + S.data.query),
      ∀ hist, ChronologicalHistory hist →
        strictPastInput E.world.world t hist ω ∈ S.data.inputs ub)
    (offered : Fin (d + 3) → Prop) [DecidablePred offered]
    (boff : ℝ) (hboff : 0 < boff) (hboff_le : boff ≤ S.data.bxQ)
    (ΓT ΓB ΓQ : PageFamily.Coord (d + 3) → ℝ)
    (hloadT : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω →
      ∀ s ∈ Ioc (0 : ℝ≥0) T, ∀ c, ∑ j, (E.ownLoading ω s c j) ^ 2 ≤ (ΓT c) ^ 2)
    (hloadB : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω →
      ∀ s ∈ Ioc T (T + S.data.blank), ∀ c, ∑ j, (E.ownLoading ω s c j) ^ 2 ≤ (ΓB c) ^ 2)
    (hloadQ : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω →
      ∀ s ∈ Ioc (T + S.data.blank) (T + S.data.blank + S.data.query),
      ∀ c, ∑ j, (E.ownLoading ω s c j) ^ 2 ≤ (ΓQ c) ^ 2)
    (θ : ℝ) (hθ : ∀ ω, (E.supportHistory ω).pause false = θ)
    (hblank_length : θ ≤ (S.data.blank : ℝ))
    (hguard : ∀ ω t i, (E.supportHistory ω).reads.guards false
      ((E.supportHistory ω).realPath t) i =
        if i.val < d then FullTraining.Parameters.score (P := P) (E.supportHistory ω) t i else -1)
    (heligible : ∀ i : Fin (d + 3), i.val < d →
      S.data.cleared ((S.data.blank : ℝ) - θ) + (P.γ + P.γminus) * S.data.Δv < C.need i)
    (huboff : ∀ i : Fin (d + 3), i.val < d → ¬offered i → ub i = 0)
    (hoffmargin : ∀ i : Fin (d + 3), i.val < d → ¬offered i →
      S.data.scoreError + 2 * boff < C.need i) :
    ∃ A : Set Ω, MeasurableSet A ∧
      1 - S.data.failure q ΓT ΓB ΓQ offered boff ≤ E.ground.μ.real A ∧
      ∀ ω ∈ A,
        let G := E.supportHistory ω
        let a := (T : ℝ) + S.data.blank
        let H := a + S.data.query
        E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ c, |TrainingFamily.slowState (G.state T) c - C.terminal c| ≤ C.error) ∧
        Continued C S.data G ∧
        (∀ t ∈ Ioc a H, ∀ i, |G.target i t - C.target ub i| ≤ S.data.targetError) ∧
        (∀ t : HorizonTime
          ((TrainingFamily.queryHorizon (add_nonneg T.coe_nonneg S.data.blank.coe_nonneg)
            S.data.query.coe_nonneg : ℝ) -
          (TrainingFamily.queryCut (add_nonneg T.coe_nonneg S.data.blank.coe_nonneg)
            S.data.query.coe_nonneg : ℝ)), ∀ i,
          |FullTraining.Parameters.score (P := P) G (a + t) i -
            (TrainingFamily.noisyQuery G (add_nonneg T.coe_nonneg S.data.blank.coe_nonneg)
              S.data.query.coe_nonneg (C.target ub) i t - C.need i)| ≤ S.data.scoreError) ∧
        (∀ t ∈ Icc (0 : ℝ) S.data.query, ∀ i,
          |FullTraining.Parameters.score (P := P) G (a + t) i -
            (held P.base.activity.ν (C.target ub i) t - C.need i)| ≤
              S.data.deterministicError) ∧
        (∀ t ∈ Icc a H, ∀ i, ¬offered i → G.reads.guards false (G.realPath t) i < 0) ∧
        max ((G.native H false).release (RetainedClock.nextIndex
          (nativeActionHistory ((G.native H false).closedPrefix a
            (le_add_of_nonneg_right S.data.query.coe_nonneg))))) a - a = 0 := by
  obtain ⟨A, hA, hμ, hpaid⟩ := FullTraining.Parameters.read_event S E hdata hstart
    hir hπ hπ1 q hq hcap sample hmarginal hT hH K hTK initial ub hub htrain hblank hquery
    offered boff hboff hboff_le ΓT ΓB ΓQ hloadT hloadB hloadQ
  refine ⟨A, hA, hμ, ?_⟩
  intro ω hω G a H
  obtain ⟨hg, htrainPaid, hcontinued, hinput, hnQ, hnoff⟩ := hpaid ω hω
  have htarget := continued_target S G (hdata ω) T.coe_nonneg hcontinued ub hub hinput
  have hscore := continued_noisy_score S G (hdata ω) T.coe_nonneg hcontinued ub hub hinput
  have hdet := continued_deterministic_score S G (hdata ω) T.coe_nonneg hcontinued ub hub
    hinput (fun t ht i ↦ hnQ t ht (.inr (.inl i)))
  refine ⟨hg, htrainPaid, hcontinued, htarget, hscore, hdet, ?_, ?_⟩
  · intro t ht i hi
    rw [hguard]
    split_ifs with hout
    · have htt : t - a ∈ Icc (0 : ℝ) S.data.query :=
        ⟨by linarith [ht.1], by dsimp [H] at ht; linarith [ht.2]⟩
      have hb := offmenu_score S G (hdata ω) T.coe_nonneg hcontinued ub hub hinput
        hboff.le i (huboff i hout hi) (fun s hs ↦ hnoff s hs i hi) (t - a) htt
      simp only [a, add_sub_cancel] at hb
      exact lt_of_le_of_lt hb (by linarith [hoffmargin i hout hi])
    · norm_num
  · exact eligible S G T.coe_nonneg hcontinued θ (hθ ω) hblank_length
      (hguard ω) heligible

end
end MindFormal.A617Choice

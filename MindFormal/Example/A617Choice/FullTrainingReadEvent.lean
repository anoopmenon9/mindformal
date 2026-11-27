import MindFormal.Example.A617Choice.FullTrainingAcquisitionEvent
import MindFormal.Example.A617Choice.FullTrainingOffNoise
import MindFormal.Example.A617Choice.FullTrainingDeterministicScore
import MindFormal.Example.A617Choice.TrainingReadInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open Set MeasureTheory Matrix TrainingFamily A617Judgment A617Judgment.Episodes
open scoped NNReal BigOperators
variable {d k : ℕ} {P : Parameters d} {cue : Fin k → Fin d}
  {reward : Fin 2 → Fin k → ℝ} {Q : Generator (Fin k)} {π : Fin k → ℝ} {T : ℝ≥0}
  {C : TrainingCertificate P cue reward Q π T}

def TrainingCertificate.price (C : TrainingCertificate P cue reward Q π T)
    (q : ℝ≥0) (Γ : PageFamily.Coord (d + 3) → ℝ) : ℝ :=
  min 1 ((P.model C.U cue reward).occupationFailure Q π P.base.activity.ν
    (1 - P.base.activity.g) T q C.z + rowPrice T C.bx C.bw C.bv Γ)

def ReadData.failure (R : ReadData C) (q : ℝ≥0)
    (ΓT ΓB ΓQ : PageFamily.Coord (d + 3) → ℝ)
    (offered : Fin (d + 3) → Prop) [DecidablePred offered] (boff : ℝ) : ℝ :=
  min 1 (C.price q ΓT + rowPrice R.blank R.bxB R.bwB R.bvB ΓB +
    queryPrice R.query offered R.bxQ boff R.bwQ R.bvQ ΓQ)

def ReadData.inputs (R : ReadData C) (ub : Fin (d + 3) → ℝ) : Set (Fin (d + 3) → ℝ) :=
  {u | (∀ i, 0 ≤ u i - ub i ∧ u i - ub i ≤ R.extra) ∧
    ∀ b, |u (primaryPort d b) / P.dp| ≤ R.delivered}

variable (S : ReadCertificate C)
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω (d + 3) 2 Unit Unit J)

/-- RT1.12--15 on an existing compatible complete experiment. All read
bounds concern the primitive world at every chronological history; all
occupation and Brownian events are derived. The same original finite
noise rows may depend on received input, state and native focus. -/
theorem read_event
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
      ∀ c, ∑ j, (E.ownLoading ω s c j) ^ 2 ≤ (ΓQ c) ^ 2) :
    ∃ A : Set Ω, MeasurableSet A ∧ 1 - S.data.failure q ΓT ΓB ΓQ offered boff ≤ E.ground.μ.real A ∧
      ∀ ω ∈ A, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ c, |slowState ((E.supportHistory ω).state T) c - C.terminal c| ≤ C.error) ∧
        Continued C S.data (E.supportHistory ω) ∧
        (∀ t ∈ Ioc ((T : ℝ) + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
          0 ≤ (E.supportHistory ω).input t i - ub i ∧
          (E.supportHistory ω).input t i - ub i ≤ S.data.extra) ∧
        (∀ t ∈ Icc ((T : ℝ) + S.data.blank) (T + S.data.blank + S.data.query), ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c -
            (E.supportHistory ω).driver ((T : ℝ) + S.data.blank).toNNReal c| ≤
              trainingAllowance S.data.bxQ S.data.bwQ S.data.bvQ c) ∧
        ∀ t ∈ Icc ((T : ℝ) + S.data.blank) (T + S.data.blank + S.data.query), ∀ i, ¬offered i →
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i)) -
            (E.supportHistory ω).driver ((T : ℝ) + S.data.blank).toNNReal (.inr (.inl i))| ≤
              boff := by
  let R := S.data
  let := E.ground.probability
  have hTH : T ≤ E.horizon := (le_add_of_nonneg_right R.blank.coe_nonneg).trans
    ((le_add_of_nonneg_right R.query.coe_nonneg).trans hH)
  have hTB : T + R.blank ≤ E.horizon := (le_add_of_nonneg_right R.query.coe_nonneg).trans hH
  obtain ⟨At, hAt, hμt, ht⟩ := acquisition_event C E hdata hstart hir hπ hπ1 q hq hcap
    sample hmarginal hT hTH K hTK initial htrain ΓT hloadT
  obtain ⟨Ab, hAb, hμb, hb⟩ := phase_noise_event E T R.blank R.blank_pos hTB
    R.bxB_pos R.bwB_pos R.bvB_pos ΓB hloadB
  obtain ⟨Aq, hAq, hμq, hqnoise⟩ := query_noise_event E (T + R.blank) R.query R.query_pos hH
    offered R.bxQ_pos hboff R.bwQ_pos R.bvQ_pos hboff_le ΓQ hloadQ
  have hμtb := pair_event_mass E.ground.μ At Ab hAt hAb hμt hμb
  have hμall := pair_event_mass E.ground.μ (At ∩ Ab) Aq (hAt.inter hAb) hAq hμtb hμq
  refine ⟨(At ∩ Ab) ∩ Aq, (hAt.inter hAb).inter hAq, ?_, ?_⟩
  · exact (sub_le_sub_left (min_le_min le_rfl
      (add_le_add (min_le_right 1 _) le_rfl)) 1).trans hμall
  · intro ω hω
    obtain ⟨hg, hn, hw, hv, htrainPath⟩ := ht ω hω.1.1
    have hnB := (hb ω hω.1.2).2
    have hnQ := (hqnoise ω hω.2).2.1
    have hnoff := (hqnoise ω hω.2).2.2
    let G := E.supportHistory ω
    have hincB (t : ℝ) (htt : t ∈ Ioc (T : ℝ) (T + R.blank)) :
        (∀ i, 0 ≤ G.input t i ∧ G.input t i ≤ R.extra) ∧
        ∀ b, |G.input t (primaryPort d b) / P.dp| ≤ R.delivered := by
      have hi := E.input_mem_of_history_bound hg (T.coe_nonneg.trans htt.1.le)
        (hblank ω hg t htt)
      simpa only [ReadData.inputs, mem_ofPred_eq, Pi.zero_apply, sub_zero] using hi
    have hincQ (t : ℝ) (htt : t ∈ Ioc ((T : ℝ) + R.blank) (T + R.blank + R.query)) :=
      E.input_mem_of_history_bound hg
        ((add_nonneg T.coe_nonneg R.blank.coe_nonneg).trans htt.1.le)
        (hquery ω hg t htt)
    have heB (t : ℝ) (htt : t ∈ Ioc (T : ℝ) (T + R.blank)) (i) :
        |drive P.ε₀ P.L P.εF (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
          R.blankDrive := by
      have hh := TrainingFamily.received_drive_bound P.toParameters (Uq := 0) (extra := R.extra)
        (G.input t) 0 (G.pulse t) (mindValue (G.state t))
        (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        (by simpa only [Pi.zero_apply, sub_zero] using (hincB t htt).1)
        (G.pulse_mem t) i
      simpa only [zero_mul, zero_add, ReadData.blankDrive] using hh
    have heQ (t : ℝ) (htt : t ∈ Ioc ((T : ℝ) + R.blank) (T + R.blank + R.query)) (i) :
        |drive P.ε₀ P.L P.εF (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
          R.queryDrive := by
      simpa only [ReadData.queryDrive, ReadData.blankDrive, add_assoc] using
        TrainingFamily.received_drive_bound P.toParameters (G.input t) ub (G.pulse t)
          (mindValue (G.state t))
          hub (hincQ t htt).1 (G.pulse_mem t) i
    have hz : G.state 0 = 0 := by
      rw [physicalGlobal_state_zero]
      exact hstart ω
    have hc := continued_path C S G (hdata ω) T.coe_nonneg hz
      (fun t htt i ↦ hn t htt (.inr (.inl i)))
      (hw T ⟨T.coe_nonneg, le_rfl⟩) (hv T ⟨T.coe_nonneg, le_rfl⟩)
      (htrainPath T ⟨T.coe_nonneg, le_rfl⟩) heB heQ
      (fun t htt ↦ (hincB t htt).2) (fun t htt ↦ (hincQ t htt).2)
      (by simpa only [Real.toNNReal_coe] using hnB)
      (by simpa only [ ← NNReal.coe_add, Real.toNNReal_coe] using hnQ)
    refine ⟨hg, (htrainPath T ⟨T.coe_nonneg, le_rfl⟩), hc,
      (fun t htt ↦ (hincQ t htt).1), ?_, ?_⟩
    · simpa only [ ← NNReal.coe_add, Real.toNNReal_coe] using hnQ
    · simpa only [ ← NNReal.coe_add, Real.toNNReal_coe] using hnoff

end
end MindFormal.A617Choice.FullTraining.Parameters

import MindFormal.Example.A617Choice.TrainingReadWorld
import MindFormal.Example.A617Choice.TrainingQueryPath
import MindFormal.Example.A617Choice.TrainingAcquisitionEvent

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes
open scoped NNReal BigOperators
variable {d : ℕ} {P : Parameters d} {reward : Fin 2 → Fin d → ℝ}
  {Q : Generator (Fin d)} {π : Fin d → ℝ} {T : ℝ≥0}
  {C : TrainingCertificate P reward Q π T} (S : ReadCertificate C)
variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (PageFamily.Coord (d + 3)))
    (hB : CompletedEquationGround B) (H : ℝ≥0)
    (hir : Q.Irreducible) (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockSource B q (Q.markLaw q hq hcap))

set_option maxHeartbeats 1600000 in
-- Elaborating the full finite native records requires this budget.
include hir hπ hπ1 in
/-- The complete finite event on the constructed training, blank and query
history. The event is obtained from primitive occupation and original-row
noise events. It supplies every activity, trace and signed-bank cap and the
computed continuation errors; no successful history is a hypothesis. -/
theorem read_event (hT : 0 < T) (hH : T + S.data.blank + S.data.query ≤ H)
    (K : ℕ) (hTK : (T : ℝ) < K) (initial : Fin d)
    (ub : Fin (d + 3) → ℝ) (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ S.data.Uq)
    (hp : ∀ k, ub (primaryPort d k) = 0) :
    let E := S.data.readExperiment B q hq hcap clock hB H K hT hTK initial ub
      (fun i ↦ (hub i).1)
    ∃ A : Set Ω, MeasurableSet A ∧ 1 - S.data.failure q ≤ B.μ.real A ∧
      ∀ ω ∈ A, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ c, |slowState ((E.supportHistory ω).state T) c - C.terminal c| ≤ C.error) ∧
        Continued C S.data (E.supportHistory ω) ∧
        (∀ t ∈ Ioc ((T : ℝ) + S.data.blank) (T + S.data.blank + S.data.query), ∀ i,
          0 ≤ (E.supportHistory ω).input t i - ub i ∧
          (E.supportHistory ω).input t i - ub i ≤ S.data.extra) ∧
        ∀ t ∈ Icc ((T : ℝ) + S.data.blank) (T + S.data.blank + S.data.query), ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c -
            (E.supportHistory ω).driver ((T : ℝ) + S.data.blank).toNNReal c| ≤
              trainingAllowance S.data.bxQ S.data.bwQ S.data.bvQ c := by
  intro E
  let R := S.data
  let W := R.readWorld B q hq hcap clock K hT hTK initial ub (fun i ↦ (hub i).1)
  let := B.probability
  have hTH : T ≤ H := (le_add_of_nonneg_right R.blank.coe_nonneg).trans
    ((le_add_of_nonneg_right R.query.coe_nonneg).trans hH)
  have hTB : T + R.blank ≤ H := (le_add_of_nonneg_right R.query.coe_nonneg).trans hH
  obtain ⟨At, hAt, hμt, ht⟩ := acquisition_event P B hB H Q hir π hπ hπ1 q hq hcap
    clock T hT hTH K hTK reward C R.blank initial R.blankInput (R.queryInput ub)
    R.blankInput_nonnegative (R.queryInput_nonnegative ub (fun i ↦ (hub i).1))
    (R.inputBox ub) (R.inputBox_bounds ub).1 (R.inputBox_bounds ub).2.1
    (R.inputBox_bounds ub).2.2.1 (R.inputBox_bounds ub).2.2.2
  obtain ⟨Ab, hAb, hμb, hb⟩ := phase_noise_event P B hB H W T R.blank R.blank_pos
    hTB R.bxB_pos R.bwB_pos R.bvB_pos
  obtain ⟨Aq, hAq, hμq, hqnoise⟩ := phase_noise_event P B hB H W (T + R.blank)
    R.query R.query_pos hH R.bxQ_pos R.bwQ_pos R.bvQ_pos
  have hμtb := pair_event_mass B.μ At Ab hAt hAb hμt hμb
  have hμall := pair_event_mass B.μ (At ∩ Ab) Aq (hAt.inter hAb) hAq hμtb hμq
  refine ⟨(At ∩ Ab) ∩ Aq, (hAt.inter hAb).inter hAq, ?_, ?_⟩
  · apply le_trans ?_ hμall
    apply sub_le_sub_left
    apply min_le_min le_rfl
    exact add_le_add (min_le_right 1 _) le_rfl
  · intro ω hω
    obtain ⟨hg, _, hn, hw, hv, htrain⟩ := ht ω hω.1.1
    have hnB := (hb ω hω.1.2).2
    have hnQ := (hqnoise ω hω.2).2
    let G := E.supportHistory ω
    have hrec (t : ℝ) (htt : (T : ℝ) < t) :=
      R.received_after B q hq hcap clock hB H K hT hTK initial ub
        (fun i ↦ (hub i).1) hp ω hg t htt
    have hincB (t : ℝ) (htt : t ∈ Ioc (T : ℝ) (T + R.blank)) :
        (∀ i, 0 ≤ G.input t i ∧ G.input t i ≤ R.extra) ∧
        ∀ k, |G.input t (primaryPort d k) / P.dp| ≤ R.delivered := by
      have hh := hrec t htt.1
      simpa only [ite_eq_left htt.2, Pi.zero_apply, sub_zero] using hh
    have hincQ (t : ℝ) (htt : t ∈ Ioc ((T : ℝ) + R.blank) (T + R.blank + R.query)) :
        (∀ i, 0 ≤ G.input t i - ub i ∧ G.input t i - ub i ≤ R.extra) ∧
        ∀ k, |G.input t (primaryPort d k) / P.dp| ≤ R.delivered := by
      have hh := hrec t (lt_of_le_of_lt (le_add_of_nonneg_right R.blank.coe_nonneg) htt.1)
      simpa only [ite_eq_right (not_le.mpr htt.1)] using hh
    have heB (t : ℝ) (htt : t ∈ Ioc (T : ℝ) (T + R.blank)) (i) :
        |drive P.ε₀ P.L P.εF (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
          R.blankDrive := by
      have hh := received_drive_bound P (Uq := 0) (extra := R.extra)
        (G.input t) 0 (G.pulse t) (mindValue (G.state t))
        (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        (by simpa only [Pi.zero_apply, sub_zero] using (hincB t htt).1)
        (G.pulse_mem t) i
      simpa only [zero_mul, zero_add, ReadData.blankDrive] using hh
    have heQ (t : ℝ) (htt : t ∈ Ioc ((T : ℝ) + R.blank) (T + R.blank + R.query)) (i) :
        |drive P.ε₀ P.L P.εF (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
          R.queryDrive := by
      simpa only [ReadData.queryDrive, ReadData.blankDrive, add_assoc] using
        received_drive_bound P (G.input t) ub (G.pulse t) (mindValue (G.state t))
          hub (hincQ t htt).1 (G.pulse_mem t) i
    have hc := continued_path C S G rfl T.coe_nonneg (own_start B P hB H W ω)
      (fun t htt i ↦ hn t htt (.inr (.inl i)))
      (hw T ⟨T.coe_nonneg, le_rfl⟩) (hv T ⟨T.coe_nonneg, le_rfl⟩)
      (htrain T ⟨T.coe_nonneg, le_rfl⟩) heB heQ
      (fun t htt ↦ (hincB t htt).2) (fun t htt ↦ (hincQ t htt).2)
      (by simpa only [G, E, W, ReadData.readExperiment, ReadData.readWorld, R,
        Real.toNNReal_coe] using hnB)
      (by simpa only [G, E, W, ReadData.readExperiment, ReadData.readWorld, R,
        ← NNReal.coe_add, Real.toNNReal_coe] using hnQ)
    refine ⟨hg, (htrain T ⟨T.coe_nonneg, le_rfl⟩), hc,
      (fun t htt ↦ (hincQ t htt).1), ?_⟩
    simpa only [G, E, W, ReadData.readExperiment, ReadData.readWorld, R,
      ← NNReal.coe_add, Real.toNNReal_coe] using hnQ

end
end MindFormal.A617Choice.TrainingFamily

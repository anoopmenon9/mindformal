import MindFormal.Example.A617Judgment.EpisodeTwoPulseEvent
import MindFormal.Example.A617Judgment.EpisodeTwoPulseBalanced
import MindFormal.Example.A617Judgment.EpisodeFiniteCalibration
set_option linter.style.header false

/-! The balanced two-pulse read is obtained from the native acquisition
event. All parameters below are primitive N3/N5 numerical certificates;
neither a learned state nor a successful reading is supplied. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E Hport : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype Hport]
    [Nonempty E] [Nonempty Hport] {N : ℕ} [NeZero N]

def pulseExperiment (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (Hpulse : ℝ≥0) {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) :=
  experimentWorld C.P B hB (C.T+C.J.Lq+C.J.H)
    (twoPulseWorld C.P B q ((presentationGenerator R label).markLaw q hq hcap) clock
      C.D.U_pos.le C.J.Lq Hpulse (show 0 < (C.T : ℝ) from C.T_pos) hTK initial
      (label (.inl a)) (label (.inl b)))

def pulseJudgment (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (Hpulse : ℝ≥0) {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N)
    (a b : E) (ω : Ω) (h : Hport) : ℝ :=
  let X := pulseExperiment B hB R label q hq hcap clock C Hpulse hTK initial a b
  mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H))
    (label (.inr h))/calibrationUnit R C

theorem balanced_pulse_event
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N) (hbal : R.Balanced)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (hG : ∀ i j, 0 ≤ C.G i j) (Hpulse : ℝ≥0) (hH : C.J.H = Hpulse + Hpulse)
    {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) :
    let X := pulseExperiment B hB R label q hq hcap clock C Hpulse hTK initial a b
    ∃ S : Set Ω, MeasurableSet S ∧ 1-C.price q ≤ B.μ.real S ∧
      ∀ ω ∈ S, X.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
          |mindRelation ((X.supportHistory ω).state t) i j-
            learnedMatrix C.P (presentationGenerator R label) (presentationOccupancy R label)
              C.D.U t i j| ≤ C.delta) ∧
        (∀ t ∈ Icc (0 : ℝ) (C.T+C.J.Lq+C.J.H), ∀ i,
          0 ≤ mindActivity ((X.supportHistory ω).state t) i ∧
            mindActivity ((X.supportHistory ω).state t) i ≤ C.J.X) ∧
        (∀ h, |pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial a b ω h-
            (R.P a h*MindFormal.LikelihoodCalculus.oldPulse (C.P.activity.ν*Hpulse)+
              R.P b h*MindFormal.LikelihoodCalculus.newPulse (C.P.activity.ν*Hpulse))| ≤
          pulseReadError C.P R label C.D.U C.G C.J.M C.Ex Hpulse a b) := by
  intro X
  obtain ⟨S,hS,hp,hpoint⟩ := two_pulse_event C.P B hB (C.T+C.J.Lq+C.J.H)
    (presentationGenerator R label) (presentation_irreducible R label)
    (presentationOccupancy R label) (presentation_stationary R label)
    (presentation_sum R label) (presentation_positive R label)
    q hq hcap clock C.T C.T_pos K hTK C.D C.J (by rfl) Hpulse initial
    (label (.inl a)) (label (.inl b))
  refine ⟨S,hS,hp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,hacq,hact,hread⟩ := hpoint ω hω
  refine ⟨hg,hsimple,hacq,hact,?_⟩
  intro h
  have ht : 2*(Hpulse : ℝ)=(C.J.H : ℝ) := by
    rw [hH,NNReal.coe_add]
    ring
  have hr := hread (2*Hpulse) ⟨by positivity,ht.le⟩ (label (.inr h))
  have hb := balanced_pulse_error C.P R label hbal C.D.amplitude_pos C.J.cutoff
    C.J.M_nonneg Hpulse.coe_nonneg C.G hG C.J.row_bound C.J.query_contract a b h hr
  simpa only [pulseJudgment,pulseExperiment,calibrationUnit,TrainingRead.Ex,
    TrainingRead.delta,ht] using hb

end
end MindFormal.A617Judgment.EpisodeFamily

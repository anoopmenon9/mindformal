import MindFormal.Example.A617Judgment.EpisodePulseRestEvent
import MindFormal.Example.A617Judgment.EpisodeBalancedRest
import MindFormal.Example.A617Judgment.EpisodePulseRead
set_option linter.style.header false

namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes PageReductions.Query
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E Hport : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype Hport]
    [Nonempty E] [Nonempty Hport] {N : ℕ} [NeZero N]

def lastEvidenceLiveError (R : Table E Hport) {label : E ⊕ Hport ≃ Fin N}
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (Hpulse : ℝ) : ℝ :=
  (C.J.X*Real.exp (-C.P.activity.ν*(1-rate N C.P.activity.σ C.J.M)*Hpulse)+
    (N*(N+1)*C.J.X*continuationMatrixError (N := N) C.P C.delta (C.J.Lq+C.J.H)
      C.J.X C.J.K1 C.J.bw/C.P.activity.σ+4*C.J.bq)/(1-rate N C.P.activity.σ C.J.M))/
      calibrationUnit R C

def NativePulseBayesBound
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (Hpulse : ℝ≥0) {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) : Prop :=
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
            R.P b h| ≤ balancedRestError C.P R label C.D.U C.G C.J.M b+
              lastEvidenceLiveError R C Hpulse)

theorem pulse_bayes_bound_event
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N) (hbal : R.Balanced)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (hG : ∀ i j, 0 ≤ C.G i j) (Hpulse : ℝ≥0) (hH : C.J.H = Hpulse + Hpulse)
    {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) :
    NativePulseBayesBound B hB R label q hq hcap clock C Hpulse hTK initial a b := by
  unfold NativePulseBayesBound
  intro X
  obtain ⟨S,hS,hp,hpoint⟩ := two_pulse_rest_event C.P B hB (C.T+C.J.Lq+C.J.H)
    (presentationGenerator R label) (presentation_irreducible R label)
    (presentationOccupancy R label) (presentation_stationary R label)
    (presentation_sum R label) (presentation_positive R label)
    q hq hcap clock C.T C.T_pos K hTK C.D C.J (by rfl) Hpulse hH initial
    (label (.inl a)) (label (.inl b))
  have hs : 0 < calibrationUnit R C := by
    dsimp only [calibrationUnit,probabilityUnit]
    exact div_pos (mul_pos (sub_pos.mpr C.J.cutoff)
      (R.calibrationCoefficient_pos C.D.amplitude_pos C.P.rate_pos))
      (mul_pos (by norm_num) C.P.activity.σ_pos)
  refine ⟨S,hS,hp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,hacq,hact,z,hz,hzb,hread⟩ := hpoint ω hω
  refine ⟨hg,hsimple,hacq,hact,?_⟩
  obtain ⟨w,hw,_,hu,hclosed⟩ := frozen_closed_rest C.P.activity.σ_pos C.P.activity.g_pos
    C.J.cutoff C.J.M_nonneg C.G (label (.inl b)) C.J.row_bound C.J.query_contract
  have hzw : z=w := hu z hz
  subst z
  intro h
  have hne : label (.inr h) ≠ label (.inl b) := by
    intro he
    exact Sum.inr_ne_inl (label.injective he)
  have hrest := balanced_rest_error C.P R label hbal C.D.amplitude_pos C.J.cutoff
    C.G hG C.J.M b h (w (label (.inr h))) (hclosed _ hne)
  have he := hread Hpulse ⟨Hpulse.coe_nonneg,le_rfl⟩ (label (.inr h))
  have ht : (Hpulse : ℝ)+Hpulse=C.J.H := by rw [hH,NNReal.coe_add]
  have he' : |mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H))
      (label (.inr h))-w (label (.inr h))| ≤
      calibrationUnit R C*lastEvidenceLiveError R C Hpulse := by
    change |mindActivity ((X.supportHistory ω).state
      (C.T+C.J.Lq+Hpulse+Hpulse)) (label (.inr h))-w (label (.inr h))| ≤ _ at he
    rw [add_assoc ((C.T : ℝ)+C.J.Lq),ht] at he
    dsimp only [lastEvidenceLiveError]
    rw [mul_div_cancel₀ _ (ne_of_gt hs)]
    exact he
  have hdiv : |mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H))
      (label (.inr h))/calibrationUnit R C-w (label (.inr h))/calibrationUnit R C| ≤
      lastEvidenceLiveError R C Hpulse := by
    rw [← sub_div,abs_div,abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using he')
  have hh := (abs_sub_le
    (mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H))
      (label (.inr h))/calibrationUnit R C)
    (w (label (.inr h))/calibrationUnit R C) (R.P b h)).trans
      (add_le_add hdiv hrest)
  simpa only [pulseJudgment,add_comm] using hh

end
end MindFormal.A617Judgment.EpisodeFamily

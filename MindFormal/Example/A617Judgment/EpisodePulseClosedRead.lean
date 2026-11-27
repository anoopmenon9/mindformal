import MindFormal.Example.A617Judgment.EpisodePulseLogField
import MindFormal.Example.A617Judgment.EpisodePulseRead
import MindFormal.Tools.A617Judgment.EpisodePulseSum
set_option linter.style.header false

/-! PN3 U2--U6 on the actual acquired, uninterrupted two-pulse run. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes MindFormal.LikelihoodCalculus
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E Hport : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype Hport]
    [Nonempty E] [Nonempty Hport] {N : ℕ} [NeZero N]

def pulseSeqError (R : Table E Hport) {label : E ⊕ Hport ≃ Fin N}
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label)) : ℝ :=
  (C.Ex+(1/2-C.P.activity.g)*(PageReductions.Query.rate N C.P.activity.σ C.J.M)^2/
    (1-PageReductions.Query.rate N C.P.activity.σ C.J.M))/calibrationUnit R C

def PulseEndpointBounds (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (Hpulse : ℝ≥0) (a b : E) (J : ℝ → Hport → ℝ) : Prop :=
  let s := calibrationUnit R C
  let F := fun h ↦ firstPulseLog C.P.activity.ν C.P.activity.σ C.P.activity.g Hpulse
    C.G (label (.inl a)) (label (.inr h)) C.P.activity.ν_pos.le Hpulse.coe_nonneg
  let U := fun h ↦ twoPulseLog C.P.activity.ν C.P.activity.σ C.P.activity.g Hpulse
    C.G (label (.inl a)) (label (.inl b)) (label (.inr h))
      C.P.activity.ν_pos.le Hpulse.coe_nonneg
  (∀ h, |J Hpulse h-F h/s| ≤ pulseSeqError R C) ∧
  (∀ h, |J C.J.H h-U h/s| ≤ pulseSeqError R C) ∧
  (∀ h, |(J C.J.H h-J Hpulse h)-(U h-F h)/s| ≤ pulseSeqError R C+pulseSeqError R C) ∧
  (R.Balanced → ∀ h,
    |J C.J.H h-(R.P a h*oldPulse (C.P.activity.ν*Hpulse)+
      R.P b h*newPulse (C.P.activity.ν*Hpulse))| ≤
      pulseReadError C.P R label C.D.U C.G C.J.M C.Ex Hpulse a b) ∧
  (R.Balanced → |(∑ h, J C.J.H h)-
      (oldPulse (C.P.activity.ν*Hpulse)+newPulse (C.P.activity.ν*Hpulse))| ≤
    (Fintype.card Hport : ℝ)*pulseReadError C.P R label C.D.U C.G C.J.M C.Ex Hpulse a b)

def ClosedPulsePoint
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (Hpulse : ℝ≥0) {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) (ω : Ω) : Prop :=
  let X := pulseExperiment B hB R label q hq hcap clock C Hpulse hTK initial a b
  X.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
    (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
      |mindRelation ((X.supportHistory ω).state t) i j-
        learnedMatrix C.P (presentationGenerator R label) (presentationOccupancy R label)
          C.D.U t i j| ≤ C.delta) ∧
    (∀ t ∈ Icc (0 : ℝ) (C.T+C.J.Lq+C.J.H), ∀ i,
      0 ≤ mindActivity ((X.supportHistory ω).state t) i ∧
        mindActivity ((X.supportHistory ω).state t) i ≤ C.J.X) ∧
    PulseEndpointBounds R label C Hpulse a b (fun t h ↦
      mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+t)) (label (.inr h))/calibrationUnit R C)

theorem closed_pulse_event
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (hG : ∀ i j, 0 ≤ C.G i j) (Hpulse : ℝ≥0) (hH : C.J.H = Hpulse + Hpulse)
    {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) :
    ∃ S : Set Ω, MeasurableSet S ∧ 1-C.price q ≤ B.μ.real S ∧
      ∀ ω ∈ S, ClosedPulsePoint B hB R label q hq hcap clock C Hpulse hTK initial a b ω := by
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
  let X := pulseExperiment B hB R label q hq hcap clock C Hpulse hTK initial a b
  let J := fun (t : ℝ) (h : Hport) ↦
    mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+t)) (label (.inr h))/calibrationUnit R C
  have hcompare (t : ℝ) (ht : t ∈ Icc (0 : ℝ) C.J.H) (i : Fin N) :
      |mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+t)) i-
        secondPulse (ν := C.P.activity.ν) (g := C.P.activity.g) C.P.activity.σ_pos
          C.J.M_nonneg C.G C.J.row_bound C.J.query_contract (label (.inl a))
            (label (.inl b)) Hpulse t i| ≤
        C.Ex+(1/2-C.P.activity.g)*(PageReductions.Query.rate N C.P.activity.σ C.J.M)^2/
          (1-PageReductions.Query.rate N C.P.activity.σ C.J.M) := hread t ht i
  have hs : 0 < calibrationUnit R C := by
    dsimp [calibrationUnit,probabilityUnit]
    exact div_pos (mul_pos (sub_pos.mpr C.J.cutoff)
      (R.calibrationCoefficient_pos C.D.amplitude_pos C.P.rate_pos))
        (mul_pos (by norm_num) C.P.activity.σ_pos)
  have ht : 2*(Hpulse : ℝ)=(C.J.H : ℝ) := by rw [hH,NNReal.coe_add]; ring
  have ht1 : (Hpulse : ℝ) ≤ C.J.H := by linarith [Hpulse.coe_nonneg]
  have hn (e : E) (h : Hport) : label (.inr h) ≠ label (.inl e) := by
    intro he
    have hh := label.injective he
    cases hh
  have hfirst (h : Hport) :
      |J Hpulse h-firstPulseLog C.P.activity.ν C.P.activity.σ C.P.activity.g Hpulse C.G
        (label (.inl a)) (label (.inr h)) C.P.activity.ν_pos.le Hpulse.coe_nonneg/
          calibrationUnit R C| ≤ pulseSeqError R C := by
    have he := hcompare Hpulse ⟨Hpulse.coe_nonneg,ht1⟩ (label (.inr h))
    rw [firstPulse_log C.P.activity.ν_pos C.P.activity.σ_pos C.P.activity.g_pos.le
      C.J.cutoff.le Hpulse.coe_nonneg C.J.M_nonneg C.G hG C.J.row_bound C.J.query_contract
        (label (.inl a)) (label (.inl b)) (label (.inr h)) (hn a h) (hn b h)] at he
    dsimp only [J]
    rw [← sub_div,abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right he hs.le
  have hsecond (h : Hport) :
      |J C.J.H h-twoPulseLog C.P.activity.ν C.P.activity.σ C.P.activity.g Hpulse C.G
        (label (.inl a)) (label (.inl b)) (label (.inr h)) C.P.activity.ν_pos.le
          Hpulse.coe_nonneg/calibrationUnit R C| ≤ pulseSeqError R C := by
    have he := hcompare (2*Hpulse) ⟨by positivity,ht.le⟩ (label (.inr h))
    rw [twoPulse_log C.P.activity.ν_pos C.P.activity.σ_pos C.P.activity.g_pos.le
      C.J.cutoff.le Hpulse.coe_nonneg C.J.M_nonneg C.G hG C.J.row_bound C.J.query_contract
        (label (.inl a)) (label (.inl b)) (label (.inr h)) (hn a h) (hn b h),ht] at he
    dsimp only [J]
    rw [← sub_div,abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right he hs.le
  have hbalanced (hb : R.Balanced) (h : Hport) :
      |J C.J.H h-(R.P a h*oldPulse (C.P.activity.ν*Hpulse)+
        R.P b h*newPulse (C.P.activity.ν*Hpulse))| ≤
          pulseReadError C.P R label C.D.U C.G C.J.M C.Ex Hpulse a b := by
    have he := hread (2*Hpulse) ⟨by positivity,ht.le⟩ (label (.inr h))
    have hbnd := balanced_pulse_error C.P R label hb C.D.amplitude_pos C.J.cutoff
      C.J.M_nonneg Hpulse.coe_nonneg C.G hG C.J.row_bound C.J.query_contract a b h he
    simpa only [J,X,pulseExperiment,calibrationUnit,TrainingRead.Ex,TrainingRead.delta,ht] using
        hbnd
  refine ⟨hfirst,hsecond,?_,hbalanced,?_⟩
  · intro h
    have ha := hfirst h
    have hb := hsecond h
    have he := abs_sub_le
      (J C.J.H h-twoPulseLog C.P.activity.ν C.P.activity.σ C.P.activity.g Hpulse C.G
        (label (.inl a)) (label (.inl b)) (label (.inr h)) C.P.activity.ν_pos.le
          Hpulse.coe_nonneg/calibrationUnit R C) 0
      (J Hpulse h-firstPulseLog C.P.activity.ν C.P.activity.σ C.P.activity.g Hpulse C.G
        (label (.inl a)) (label (.inr h)) C.P.activity.ν_pos.le Hpulse.coe_nonneg/
          calibrationUnit R C)
    simp only [sub_zero,zero_sub,abs_neg] at he
    convert he.trans (add_le_add hb ha) using 1
    congr 1
    dsimp only [J,X]
    ring
  · intro hb
    exact pulse_sum_error R a b _ _ _ _ (hbalanced hb)

end
end MindFormal.A617Judgment.EpisodeFamily

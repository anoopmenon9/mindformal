import MindFormal.Example.A617Judgment.EpisodePulseRead
set_option linter.style.header false

/-! Both physical orders have their own continuing native pool and their
own error allowance. Their events are intersected without independence. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes MindFormal.LikelihoodCalculus
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E Hport : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype Hport]
    [Nonempty E] [Nonempty Hport] {N : ℕ} [NeZero N]

theorem native_pulse_order
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N) (hbal : R.Balanced)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (hG : ∀ i j, 0 ≤ C.G i j) (Hpulse : ℝ≥0) (hH : C.J.H = Hpulse + Hpulse)
    {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) :
    let J := pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial
    let ηab := pulseReadError C.P R label C.D.U C.G C.J.M C.Ex Hpulse a b
    let ηba := pulseReadError C.P R label C.D.U C.G C.J.M C.Ex Hpulse b a
    let z := C.P.activity.ν*Hpulse
    ∃ S : Set Ω, MeasurableSet S ∧ 1-min 1 (C.price q+C.price q) ≤ B.μ.real S ∧
      ∀ ω ∈ S, ∀ h : Hport,
        |(J a b ω h-J b a ω h)-(R.P b h-R.P a h)*orderCoefficient z| ≤ ηab+ηba ∧
        (ηab+ηba < |(R.P b h-R.P a h)*orderCoefficient z| →
          ((0 < J a b ω h-J b a ω h) ↔ 0 < (R.P b h-R.P a h)*orderCoefficient z) ∧
          ((J a b ω h-J b a ω h < 0) ↔ (R.P b h-R.P a h)*orderCoefficient z < 0)) := by
  intro J ηab ηba z
  let := B.probability
  obtain ⟨Sab,hSab,hpab,hab⟩ := balanced_pulse_event B hB R label hbal q hq hcap clock
    C hG Hpulse hH hTK initial a b
  obtain ⟨Sba,hSba,hpba,hba⟩ := balanced_pulse_event B hB R label hbal q hq hcap clock
    C hG Hpulse hH hTK initial b a
  refine ⟨Sab∩Sba,hSab.inter hSba,pair_event_mass B.μ Sab Sba hSab hSba hpab hpba,?_⟩
  intro ω hω h
  have ha := (hab ω hω.1).2.2.2.2 h
  have hb := (hba ω hω.2).2.2.2.2 h
  have hm := pulse_read_margin z (R.P a h) (R.P b h) 0
    (J a b ω h) (J b a ω h) ηab ηba
    (by simpa only [zero_add] using ha) (by simpa only [zero_add] using hb)
  exact hm

end
end MindFormal.A617Judgment.EpisodeFamily

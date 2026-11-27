import MindFormal.Example.A617Judgment.EpisodePulseClosedRead
set_option linter.style.header false

/-! The threshold-aware closed contrast U4 compares two matched native
preparations. Both endpoint and leading-order bounds remain available. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes MindFormal.LikelihoodCalculus
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E Hport : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype Hport]
    [Nonempty E] [Nonempty Hport] {N : ℕ} [NeZero N]

def closedPulseRead (R : Table E Hport) {label : E ⊕ Hport ≃ Fin N}
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (Hpulse : ℝ≥0) (a b : E) (h : Hport) : ℝ :=
  twoPulseLog C.P.activity.ν C.P.activity.σ C.P.activity.g Hpulse C.G
    (label (.inl a)) (label (.inl b)) (label (.inr h)) C.P.activity.ν_pos.le
      Hpulse.coe_nonneg/calibrationUnit R C

def NativeClosedPulseBattery
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (Hpulse : ℝ≥0) {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) : Prop :=
  let J := pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial
  let D := fun h ↦ closedPulseRead R C Hpulse a b h-closedPulseRead R C Hpulse b a h
  let d := pulseSeqError R C+pulseSeqError R C
  ∃ S : Set Ω, MeasurableSet S ∧ 1-min 1 (C.price q+C.price q) ≤ B.μ.real S ∧
    ∀ ω ∈ S,
      ClosedPulsePoint B hB R label q hq hcap clock C Hpulse hTK initial a b ω ∧
      ClosedPulsePoint B hB R label q hq hcap clock C Hpulse hTK initial b a ω ∧
      ∀ h, |(J a b ω h-J b a ω h)-D h| ≤ d ∧
        (d < |D h| →
          ((0 < J a b ω h-J b a ω h) ↔ 0 < D h) ∧
          ((J a b ω h-J b a ω h < 0) ↔ D h < 0))

theorem native_closed_pulse_battery
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (hG : ∀ i j, 0 ≤ C.G i j) (Hpulse : ℝ≥0) (hH : C.J.H = Hpulse + Hpulse)
    {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) :
    NativeClosedPulseBattery B hB R label q hq hcap clock C Hpulse hTK initial a b := by
  let := B.probability
  obtain ⟨Sab,hSab,hpab,hab⟩ := closed_pulse_event B hB R label q hq hcap clock C hG
    Hpulse hH hTK initial a b
  obtain ⟨Sba,hSba,hpba,hba⟩ := closed_pulse_event B hB R label q hq hcap clock C hG
    Hpulse hH hTK initial b a
  refine ⟨Sab∩Sba,hSab.inter hSba,pair_event_mass B.μ Sab Sba hSab hSba hpab hpba,?_⟩
  intro ω hω
  have habω := hab ω hω.1
  have hbaω := hba ω hω.2
  refine ⟨habω,hbaω,?_⟩
  intro h
  have ha := habω.2.2.2.2.2.1 h
  have hb := hbaω.2.2.2.2.2.1 h
  change |pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial a b ω h-
    closedPulseRead R C Hpulse a b h| ≤ pulseSeqError R C at ha
  change |pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial b a ω h-
    closedPulseRead R C Hpulse b a h| ≤ pulseSeqError R C at hb
  have he := abs_sub_le
    (pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial a b ω h-
      closedPulseRead R C Hpulse a b h) 0
    (pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial b a ω h-
      closedPulseRead R C Hpulse b a h)
  simp only [sub_zero,zero_sub,abs_neg] at he
  have he' : |(pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial a b ω h-
      pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial b a ω h)-
        (closedPulseRead R C Hpulse a b h-closedPulseRead R C Hpulse b a h)| ≤
      pulseSeqError R C+pulseSeqError R C := by
    convert he.trans (add_le_add ha hb) using 1
    congr 1
    ring
  exact ⟨he',fun hm ↦ margin_sign he' hm⟩

end
end MindFormal.A617Judgment.EpisodeFamily

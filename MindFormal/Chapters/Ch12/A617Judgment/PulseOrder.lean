import MindFormal.Example.A617Judgment.EpisodePulseOrder
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix Episodes EpisodeFamily MindFormal.LikelihoodCalculus
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E Hport : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype Hport]
    [Nonempty E] [Nonempty Hport] {N : ℕ} [NeZero N]

/-- 15.9.61; L620. P: the complete original-noise ground, NC1 neutral
family, balanced finite curriculum and fixed positive A3 unit. H: the
primitive finite N3/U3 acquisition, blank and two-block numerical caps,
nonnegative learned comparison and the physical equal-pulse calendar.
C: both original native preparations are constructed from zero training
states, with no blank reset and both writers and every positive innovation
retained. Their two actual fixed-unit judgments obey the full U5/U6 order
contrast allowance on one measurable event, paying the two failure bills
without independence. Its sign follows only when the leading contrast
exceeds both errors. The positive root of exp(h)=1+2h is unique; every
subroot, root and superroot coefficient branch and the strict total-weight
deficit are retained. Either ordering of the learned probabilities is
allowed, including equality and leading cancellation. No successful read,
installed posterior, mean-reference identity or desired event is assumed.
The certificate's continuing-write duration covers the blank and both
blocks. These are matched physical preparations of the same evidence
events, with each preparation's complete pool. -/
@[clause "15.9" 61]
theorem result_15_9_61_L620
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N) (hbal : R.Balanced)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (hG : ∀ i j, 0 ≤ C.G i j) (Hpulse : ℝ≥0) (hH : C.J.H = Hpulse + Hpulse)
    {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) :
    (∃! r : ℝ, 0 < r ∧ Real.exp r=1+2*r) ∧
    (∀ r : ℝ, 0 < r → Real.exp r=1+2*r →
      orderCoefficient 0=0 ∧ orderCoefficient r=0 ∧
        (∀ z, 0 < z → z < r → orderCoefficient z < 0) ∧
        (∀ z, r < z → 0 < orderCoefficient z) ∧
        (∀ z, 0 ≤ z → newPulse z+oldPulse z < 1)) ∧
    (let J := pulseJudgment B hB R label q hq hcap clock C Hpulse hTK initial
     let ηab := pulseReadError C.P R label C.D.U C.G C.J.M C.Ex Hpulse a b
     let ηba := pulseReadError C.P R label C.D.U C.G C.J.M C.Ex Hpulse b a
     let z := C.P.activity.ν*Hpulse
     ∃ S : Set Ω, MeasurableSet S ∧ 1-min 1 (C.price q+C.price q) ≤ B.μ.real S ∧
       ∀ ω ∈ S, ∀ h : Hport,
         |(J a b ω h-J b a ω h)-(R.P b h-R.P a h)*orderCoefficient z| ≤ ηab+ηba ∧
         (ηab+ηba < |(R.P b h-R.P a h)*orderCoefficient z| →
           ((0 < J a b ω h-J b a ω h) ↔ 0 < (R.P b h-R.P a h)*orderCoefficient z) ∧
           ((J a b ω h-J b a ω h < 0) ↔ (R.P b h-R.P a h)*orderCoefficient z < 0))) :=
  ⟨positive_exp_root,(fun _ hr he ↦ pulse_signs hr he),
    native_pulse_order B hB R label hbal q hq hcap clock C hG Hpulse hH hTK initial a b⟩

end
end MindFormal.A617Judgment

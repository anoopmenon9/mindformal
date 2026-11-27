import MindFormal.Example.Coholding.CH1.LinkTransfer
import MindFormal.Example.Coholding.CH1.CrossingTransfer
import MindFormal.Example.Coholding.CH1.ActivityTransfer
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Full-scope certificates for CH1.11--CH1.14. They quantify over admitted
experiments and their stated finite coefficient/mode conditions. Exact native
references, original own-noise events and all error conclusions are constructed. -/
namespace MindFormal.CoholdingCH1.Transfer
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}

def DistanceCertificate (B : FullComparison E H) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
    1-B.probabilityError ≤ (E false).ground.μ.real good ∧
    ∀ ω ∈ good, B.Outcome ω

theorem distance_certificate (B : FullComparison E H) : DistanceCertificate B := B.finite_event

def SignCertificate {B : FullComparison E H} {i : Fin N} (C : ReadControl B i) : Prop :=
  (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
    1-B.probabilityError ≤ (E false).ground.μ.real good ∧
    ∀ ω ∈ good, B.Outcome ω ∧ C.Signs ω ∧
      ∀ j (K : LinkControl C j) (t : HorizonTime (H : ℝ)), t ∈ C.reads → K.Margins ω t →
        K.Indispensable ω t ∧ K.RawIndispensable ω t) ∧
  ∀ t : HorizonTime (H : ℝ), t ∈ C.reads →
    max 0 ((E false).ground.μ.real {ω | C.error < referenceGap B i ω t}-B.probabilityError) ≤
      (E false).ground.μ.real {ω | 0 < actualGap B i ω t} ∧
    (E false).ground.μ.real {ω | 0 < actualGap B i ω t} ≤
      min 1 ((E false).ground.μ.real {ω | -C.error < referenceGap B i ω t}+B.probabilityError)

theorem sign_certificate {B : FullComparison E H} {i : Fin N}
    (C : ReadControl B i) : SignCertificate C := by
  obtain ⟨good,hm,hs,hp,hg⟩ := C.sign_event
  refine ⟨⟨good,hm,hs,hp,fun ω hω ↦ ⟨(hg ω hω).1,(hg ω hω).2,?_⟩⟩,
    C.sign_probability⟩
  intro j K t ht hmargin
  exact ⟨K.indispensable (hs hω) (hg ω hω).1 t ht hmargin,
    K.raw_indispensable (hs hω) (hg ω hω).1 t ht hmargin⟩

def CrossingCertificate {B : FullComparison E H} {i : Fin N} (C : ReadControl B i) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
    1-B.probabilityError ≤ (E false).ground.μ.real good ∧
    ∀ ω ∈ good, B.Outcome ω ∧ C.Signs ω ∧ actualGap B i ω 0 < 0 ∧
      C.Bracket ω ∧ C.LocalWidths ω

theorem crossing_certificate {B : FullComparison E H} {i : Fin N}
    (C : ReadControl B i) (uniform : ∀ t, t ∈ C.reads)
    (start_cost : ∀ ω ∈ B.stream, referenceGap B i ω 0 < -C.error) :
    CrossingCertificate C := C.crossing_event uniform start_cost

def ActivityCertificate (B : FullComparison E H) (i : Fin N) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
    1-B.probabilityError ≤ (E false).ground.μ.real good ∧
    ∀ ω ∈ good, B.Outcome ω ∧
      (∀ t ∈ Icc 0 (H : ℝ),
        |actualActivityGap B i ω t-referenceActivityGap B i ω t| ≤ 2*B.stateError) ∧
      B.Recovery i ω ∧ B.IntegratedRecovery i ω ∧ B.AwarenessClearance i ω

theorem activity_certificate (B : FullComparison E H)
    (same_rate : (E false).mind.drift.activity.ν = (E true).mind.drift.activity.ν)
    (i : Fin N) : ActivityCertificate B i := B.activity_event same_rate i

end
end MindFormal.CoholdingCH1.Transfer

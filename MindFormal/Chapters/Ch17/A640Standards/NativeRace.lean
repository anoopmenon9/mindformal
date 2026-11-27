import MindTag
import MindFormal.Run.A640Standards.EnclosedRace
import MindFormal.Chapters.Ch17.A640Standards.NativeEvents

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CalibrationTransfer
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- The literal eligible output, retaining earlier marks and both inherited
and subsequent clock releases. No outside or off-menu output is deleted. -/
def FirstEligible (ω : Ω) (index : ℕ) (winner : Fin (N a))
    (entry deadline : ℝ) : Prop :=
  ∃ t ∈ Icc entry deadline,
    (E.observed.records H ω a false).val.val index=(t,Sum.inl winner) ∧
      ∀ k, k < index → ((E.observed.records H ω a false).val.val k).2 ≠ Sum.inr () →
        ((E.observed.records H ω a false).val.val k).1 < entry

/-- UO1.14: primitive full-state and original-noise bounds construct the
event. The declared read enclosure and strict whole-interval reference
race margins then imply the first actual V mark. Read enclosures are
conditional bounds, never assumed winners. Releases can already qualify;
then L=U and the current score gaps apply. Preparation, stream, returns,
focus modes and clock failures belong to the same certificate stream.
The intended mark is the independently declared utility maximizer. -/
@[clause "19.22" 42]
theorem result_19_22_42_L641 [Finite J]
    (C : OrdinaryCertificateData (E := E) a H)
    (index : ℕ) (winner : Fin (N a)) (entry deadline L U eg es : ℝ)
    (guard score : ℝ → Fin (N a) → ℝ)
    (hentry : entry ≤ L) (hwindow : L ≤ U) (hdeadline : U ≤ deadline) (hH : U ≤ H)
    (read_enclosure : ∀ ω ∈ C.stream,
      (∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      (∀ t ∈ Icc (min (E.observed.nativeRelease H ω a false index) L) U, ∀ i,
        |E.observed.nativeGuard H ω a false t i - guard t i| ≤ eg) ∧
      ∀ t ∈ Icc L U, ∀ i, |E.observed.nativeScore H ω a false t i - score t i| ≤ es)
    (clocks : ∀ ω ∈ C.stream,
      E.observed.nativeRelease H ω a false index ≤ U ∧
        ∀ k, k < index → ((E.observed.records H ω a false).val.val k).2 ≠ Sum.inr () →
          ((E.observed.records H ω a false).val.val k).1 < entry)
    (before : ∀ ω ∈ C.stream, ∀ t,
      E.observed.nativeRelease H ω a false index ≤ t → t < L → ∀ i, guard t i < -eg)
    (qualifies : eg ≤ guard U winner)
    (dominates : ∀ t ∈ Icc L U, ∀ i, i ≠ winner → -eg ≤ guard t i →
      eg ≤ guard t winner ∧ score t i + 2 * es < score t winner)
    (failure : C.toCertificate.errorProbability < 1 / 2) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      (∀ ω ∈ good, FirstEligible (E := E) (a := a) (H := H)
        ω index winner entry deadline) ∧
      1/2 < μ.real {ω | FirstEligible (E := E) (a := a) (H := H)
        ω index winner entry deadline} := by
  obtain ⟨good,hm,hs,hp,hg⟩ := result_19_22_37_L641 C
  have ho : ∀ ω ∈ good, FirstEligible (E := E) (a := a) (H := H)
      ω index winner entry deadline := by
    intro ω hω
    have hb := fun t ht ↦ ((hg ω hω).2.2 t ht).1
    have hr := read_enclosure ω (hs hω) hb
    exact enclosed_first_margin E.observed H ω a index winner entry deadline L U eg es
      guard score hentry hwindow hdeadline (clocks ω (hs hω)).1 hH hr.1 hr.2
      (before ω (hs hω)) qualifies dominates (clocks ω (hs hω)).2
  refine ⟨good,hm,hp,ho,?_⟩
  have hh := hp.trans (measureReal_mono (fun ω hω ↦ ho ω hω))
  exact (show 1/2 < 1-C.toCertificate.errorProbability by linarith).trans_le hh

end
end MindFormal.A640Standards

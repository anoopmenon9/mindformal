import MindTag
import MindFormal.Run.CalibrationTransfer.Ordinary
import MindFormal.Chapters.Ch17.A640Standards.ReadBounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer Set
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- UO1.12 on the complete native continuation, with arbitrary entering
lockouts, unfinished pulse and causal returns. The ordinary coefficient
certificate contains only preparation/input, drift and stopped energy bounds.
The joint event, unstopping and every state/innovation estimate are outputs.
Every original row is charged once and a zero cap costs zero. -/
@[clause "19.22" 37]
theorem result_19_22_37_L641 [Finite J]
    (C : OrdinaryCertificateData (E := E) a H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
      1 - C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω ∈ good, Nonempty (NativeGeometry E a H ω) ∧
        (H : WithTop ℝ≥0) < C.toCertificate.stop ω ∧
        ∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω) ∧
          ∀ c, |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω| <
            C.allowance c := by
  let : Fintype J := Fintype.ofFinite J
  exact C.toCertificate.native_event

/-- UO1.13 uses the complete denominator and constructs the nonnegative
partitioned convolution. The 4b ordinary-floor bill has no extra boundary
correction. The event is joint in all times, contents, pulse modes and
returned streams, including returns from an earlier-than-reference act. -/
@[clause "19.22" 38]
theorem result_19_22_38_L641 [Finite J]
    (C : OrdinaryCertificateData (E := E) a H) (P : OrdinaryProfileData C)
    {χ : ℝ} (hχ : 0 < χ) (p : Fin (N a) → ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
      1 - C.toCertificate.errorProbability ≤ μ.real good ∧ ∀ ω ∈ good,
        (H : WithTop ℝ≥0) < C.toCertificate.stop ω ∧
        (∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
        P.ReadConclusions χ p ω ∧
        (∀ t ≤ H, E.observed.rawMode t ω a =
          residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
            (E.observed.records H ω a true).val t) ∧
        ∀ t : ℝ≥0, E.observed.input t ω = E.receipts.emit t
          (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω :=
  P.native_read hχ p

/-- Generic finite-margin step, applied below only after constructing the
native event from primitive coefficients. Equality at the awareness bar
stays aware and majority equality stays off. -/
theorem majority_from_enclosure {actual : Ω → ℝ} {good : Set Ω}
    (hm : MeasurableSet good) {δ ref e bar : ℝ}
    (hp : 1 - δ ≤ μ.real good) (he : ∀ ω ∈ good, |actual ω - ref| ≤ e)
    (hδ : δ < 1 / 2) (margin : e < |ref - bar|) :
    (1 / 2 < μ.real {ω | bar ≤ actual ω}) ↔ bar ≤ ref := by
  by_cases hr : bar ≤ ref
  · have hs : good ⊆ {ω | bar ≤ actual ω} := by
      intro ω hω
      have hh := (abs_le.mp (he ω hω)).1
      rw [abs_of_nonneg (sub_nonneg.mpr hr)] at margin
      change bar ≤ actual ω
      linarith
    have hp' := hp.trans (measureReal_mono hs)
    exact iff_of_true (by linarith) hr
  · have hs : {ω | bar ≤ actual ω} ⊆ goodᶜ := by
      intro ω ha hω
      have hh := (abs_le.mp (he ω hω)).2
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hr))] at margin
      change bar ≤ actual ω at ha
      linarith
    have hp' := measureReal_mono (μ := μ) hs
    have hc := probReal_add_probReal_compl (μ := μ) hm
    exact iff_of_false (by linarith) hr

/-- The native majority bit is transferred from its strict reference
margin, on the coefficient-derived event and its single failure bill. -/
@[clause "19.22" 39]
theorem result_19_22_39_L641 [Finite J]
    (C : OrdinaryCertificateData (E := E) a H) (P : OrdinaryProfileData C)
    (t : HorizonTime (H : ℝ)) (i : Fin (N a)) (bar : ℝ)
    (failure : C.toCertificate.errorProbability < 1 / 2)
    (margin : P.error i t < |P.comparison i t - bar|) :
    (1 / 2 < μ.real {ω | bar ≤ activity E.observed a t.val.toNNReal ω i}) ↔
      bar ≤ P.comparison i t := by
  obtain ⟨good,hm,_,hp,hg⟩ := P.native_read (χ := 1) (by norm_num) (fun _ ↦ 0)
  exact majority_from_enclosure hm hp
    (fun ω hω ↦ ((hg ω hω).2.2.1 t i).1) failure margin

section Contrast
variable {Q : Type*} [Fintype Q] [Finite J]
  (experiments : Q → CompleteExperiment
    (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (player : Q → A) (horizon : Q → ℝ≥0)
  (C : ∀ q, OrdinaryCertificateData (E := experiments q) (player q) (horizon q))
  (P : ∀ q, OrdinaryProfileData (C q))
  (time : ∀ q, HorizonTime (horizon q : ℝ)) (port : ∀ q, Fin (N (player q)))
  (γ : Q → ℝ) {χ : ℝ} (hχ : 0 < χ)

include hχ

/-- A linear read may combine different preparations, minds and read times
on any common original ground. Their derived events are intersected without
independence. Each complete experiment's preparation/input and row bill is
paid once; the finite contrast uses its declared coefficients and fixed unit. -/
theorem native_contrast_event :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ q, (C q).toCertificate.errorProbability) ≤ μ.real good ∧
      ∀ ω ∈ good,
      |(∑ q, γ q * likelihood (experiments q).observed (player q) χ
          (time q).val.toNNReal ω (port q)) -
        ∑ q, γ q * ((P q).comparison (port q) (time q) / χ)| ≤
        ∑ q, |γ q| * ((P q).error (port q) (time q) / χ) := by
  classical
  choose good hm hs hp hg using
    (fun q ↦ (P q).native_read hχ (fun _ ↦ 0))
  have hb (q : Q) : μ.real (good q)ᶜ ≤ (C q).toCertificate.errorProbability := by
    have hc := probReal_add_probReal_compl (μ := μ) (hm q)
    linarith [hp q]
  obtain ⟨joint,hjm,_,hj,hjp⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε := 0) (by simp) (fun q ↦ (good q)ᶜ)
    (fun q ↦ (C q).toCertificate.errorProbability) hb
    (Q := fun _ ↦ True) (Filter.Eventually.of_forall (fun _ ↦ trivial))
  refine ⟨joint,hjm,by simpa using hjp,fun ω hω ↦ ?_⟩
  apply finite_contrast_error
  intro q
  have hωq : ω ∈ good q := not_not.mp ((hj ω hω).2 q)
  exact ((hg q ω hωq).2.2.1 (time q) (port q)).2.1

/-- The complete finite linear-read bill certifies a declared tolerance.
It applies to atom sums, named unions and arbitrary signed contrasts. -/
@[clause "19.22" 40]
theorem result_19_22_40_L641 (p ε : ℝ)
    (test : |(∑ q, γ q * ((P q).comparison (port q) (time q) / χ)) - p| +
      (∑ q, |γ q| * ((P q).error (port q) (time q) / χ)) ≤ ε) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ q, (C q).toCertificate.errorProbability) ≤ μ.real good ∧
      ∀ ω ∈ good,
        |(∑ q, γ q * likelihood (experiments q).observed (player q) χ
          (time q).val.toNNReal ω (port q)) - p| ≤ ε := by
  obtain ⟨good,hm,hp,hg⟩ := native_contrast_event experiments player horizon C P time port γ hχ
  exact ⟨good,hm,hp,fun ω hω ↦
    (ReadObject.contrast_tolerance_of_error (hg ω hω)).1 test⟩

/-- The reverse strict inequality certifies inaccuracy on the same native
joint event. Positive finite allowances are never rounded to an exact read. -/
@[clause "19.22" 41]
theorem result_19_22_41_L641 (p ε : ℝ)
    (test : ε < |(∑ q, γ q * ((P q).comparison (port q) (time q) / χ)) - p| -
      (∑ q, |γ q| * ((P q).error (port q) (time q) / χ))) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ q, (C q).toCertificate.errorProbability) ≤ μ.real good ∧
      ∀ ω ∈ good,
        ε < |(∑ q, γ q * likelihood (experiments q).observed (player q) χ
          (time q).val.toNNReal ω (port q)) - p| := by
  obtain ⟨good,hm,hp,hg⟩ := native_contrast_event experiments player horizon C P time port γ hχ
  exact ⟨good,hm,hp,fun ω hω ↦
    (ReadObject.contrast_tolerance_of_error (hg ω hω)).2 test⟩

end Contrast
end
end MindFormal.A640Standards

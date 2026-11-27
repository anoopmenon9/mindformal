import MindTag
import MindFormal.Chapters.Ch17.A640Standards.RaceExits

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory GroupsWorld GivenCompleteHistory CalibrationTransfer A640Standards
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

section Battery
variable {Q T : Type*} [Fintype Q] [Finite J]
  (experiments : Q → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (player : Q → A) (horizon : Q → ℝ≥0)
  (C : ∀ q,OrdinaryCertificateData (E:=experiments q) (player q) (horizon q))
  (P : ∀ q,OrdinaryProfileData (C q))
  (time : ∀ q,HorizonTime (horizon q:ℝ)) (port : ∀ q,Fin (N (player q)))
  (γ : T → Q → ℝ) {χ : ℝ} (hχ : 0<χ)

include hχ

/-- One event for the entire finite battery. All atoms, normalization sums
and named unions use the same declared positive unit. Every complete native
preparation and every original row is charged once, without independence. -/
theorem battery_event :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (∑ q,(C q).toCertificate.errorProbability)≤μ.real good ∧
      ∀ ω∈good,∀ t:T,
        |(∑ q,γ t q*likelihood (experiments q).observed (player q) χ
          (time q).val.toNNReal ω (port q))-
          ∑ q,γ t q*((P q).comparison (port q) (time q)/χ)|≤
            ∑ q,|γ t q| *((P q).error (port q) (time q)/χ) := by
  classical
  choose good hm hs hp hg using (fun q ↦ (P q).native_read hχ (fun _ ↦ 0))
  have hb (q:Q) : μ.real (good q)ᶜ≤(C q).toCertificate.errorProbability := by
    have hc := probReal_add_probReal_compl (μ:=μ) (hm q)
    linarith [hp q]
  obtain ⟨joint,hjm,_,hj,hjp⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε:=0) (by simp) (fun q ↦ (good q)ᶜ)
    (fun q ↦ (C q).toCertificate.errorProbability) hb
    (Q:=fun _ ↦ True) (Filter.Eventually.of_forall (fun _ ↦ trivial))
  refine ⟨joint,hjm,by simpa using hjp,fun ω hω t ↦ ?_⟩
  apply finite_contrast_error
  intro q
  exact ((hg q ω (not_not.mp ((hj ω hω).2 q))).2.2.1 (time q) (port q)).2.1

/-- RM1 probability tolerance: P: the full native finite battery. H: primitive
full-state/noise/stream enclosures and the displayed tolerance reserve for
EVERY declared test (atoms, normalization and named unions). Steps: none.
C: all tests pass jointly with the single native union bill. A positive width
does not prove zero-tolerance equality; no mean calibration is inferred. -/
@[clause "19.27" 12]
theorem result_19_27_12_L642 (p ε:T→ℝ)
    (test : ∀ t,|(∑ q,γ t q*((P q).comparison (port q) (time q)/χ))-p t|+
      (∑ q,|γ t q| *((P q).error (port q) (time q)/χ))≤ε t) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (∑ q,(C q).toCertificate.errorProbability)≤μ.real good ∧
      ∀ ω∈good,∀ t,
        |(∑ q,γ t q*likelihood (experiments q).observed (player q) χ
          (time q).val.toNNReal ω (port q))-p t|≤ε t := by
  obtain ⟨good,hm,hp,hg⟩ := battery_event experiments player horizon C P time port γ hχ
  exact ⟨good,hm,hp,fun ω hω t ↦
    (ReadObject.contrast_tolerance_of_error (hg ω hω t)).1 (test t)⟩

/-- RM1 probability exclusion: P/H as for the tolerance theorem, with a
strict disjoint-band reserve for each named test. Steps: none. C: each such
violation holds on one joint complete native event, at the same fixed unit.
The original all-row, preparation, return and clock bill is retained. -/
@[clause "19.27" 13]
theorem result_19_27_13_L642 (p ε:T→ℝ)
    (test : ∀ t,ε t< |(∑ q,γ t q*((P q).comparison (port q) (time q)/χ))-p t| -
      (∑ q,|γ t q| *((P q).error (port q) (time q)/χ))) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (∑ q,(C q).toCertificate.errorProbability)≤μ.real good ∧
      ∀ ω∈good,∀ t,
        ε t< |(∑ q,γ t q*likelihood (experiments q).observed (player q) χ
          (time q).val.toNNReal ω (port q))-p t| := by
  obtain ⟨good,hm,hp,hg⟩ := battery_event experiments player horizon C P time port γ hχ
  exact ⟨good,hm,hp,fun ω hω t ↦
    (ReadObject.contrast_tolerance_of_error (hg ω hω t)).2 (test t)⟩
end Battery

section Race
variable [Finite J]
  {E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB}
  {a:A} {H:ℝ≥0}

/-- RM1.11 native inner region and utility read. P: the actual complete
continuation, all original rows and all output rivals. H: the primitive
certificate, full guard/score reference margins, inherited release clocks,
all earlier eligible times, deadline and strict failure below one half;
intended is declared independently by the outcome-utility instrument.
Steps: none. C: the actual first eligible mark is intended on the derived
joint event and agrees by strict majority. Qualified releases and ties use
IV/V's native rule; positive error never asserts trialwise optimality. -/
@[clause "19.27" 71]
theorem result_native_inner_L642 (C:OrdinaryCertificateData (E:=E) a H)
    (index:ℕ) (intended:Fin (N a)) (entry deadline:ℝ)
    (R:RaceMarginData C index intended entry deadline) :
    ∃ good:Set Ω,MeasurableSet good ∧
      1-C.toCertificate.errorProbability≤μ.real good ∧
      (∀ ω∈good,FirstEligible (E:=E) (a:=a) (H:=H) ω index intended entry deadline) ∧
      1/2<μ.real {ω|FirstEligible (E:=E) (a:=a) (H:=H) ω index intended entry deadline} :=
  R.event

/-- RM1.11 native inner region and utility read. P: the actual complete
continuation, all original rows and all output rivals. H: the primitive
certificate, full guard/score reference margins, inherited release clocks,
all earlier eligible times, deadline and strict failure below one half;
intended is declared independently by the outcome-utility instrument.
Steps: none. C: the actual first eligible mark is intended on the derived
joint event and agrees by strict majority. Qualified releases and ties use
IV/V's native rule; positive error never asserts trialwise optimality. -/
@[clause "19.27" 14]
theorem result_native_inner_L642_clause_14 (C:OrdinaryCertificateData (E:=E) a H)
    (index:ℕ) (intended:Fin (N a)) (entry deadline:ℝ)
    (R:RaceMarginData C index intended entry deadline) :
    ∃ good:Set Ω,MeasurableSet good ∧
      1-C.toCertificate.errorProbability≤μ.real good ∧
      (∀ ω∈good,FirstEligible (E:=E) (a:=a) (H:=H) ω index intended entry deadline) ∧
      1/2<μ.real {ω|FirstEligible (E:=E) (a:=a) (H:=H) ω index intended entry deadline} :=
  R.event

end Race
end
end MindFormal.A640SharedReports

import MindFormal.Chapters.Ch17.A640Standards.BasinTests
import MindFormal.Chapters.Ch17.A640Standards.NativeRegret

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal ENNReal BigOperators

variable {Ω A J Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype Q] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Every point has a complete original-noise certificate, including all
writers, returned streams and clocks. The events are constructed pointwise;
no uncountable intersection of probability-one events is asserted. -/
@[clause "19.63" 7]
theorem result_native_probability_exit_19_63_7_L641
    (E : ℝ≥0 → Q → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (player : Q → A) (H : Q → ℝ≥0)
    (C : ∀ l q, OrdinaryCertificateData (E := E l q) (player q) (H q))
    (P : ∀ l q, OrdinaryProfileData (C l q))
    (time : ∀ q, HorizonTime (H q : ℝ)) (port : ∀ q, Fin (N (player q)))
    (weight : Q → ℝ) {χ : ℝ} (hχ : 0 < χ)
    (target tolerance failure : ℝ) (L U : ℝ≥0) (hU : 0 < U)
    (inside : ∀ l, 0 < l → l < L →
      |(∑ q, weight q * ((P l q).comparison (port q) (time q) / χ)) - target| +
        (∑ q, |weight q| * ((P l q).error (port q) (time q) / χ)) ≤ tolerance)
    (inside_failure : ∀ l, 0 < l → l < L →
      min 1 (∑ q, (C l q).toCertificate.errorProbability) ≤ failure)
    (outside : tolerance <
      |(∑ q, weight q * ((P U q).comparison (port q) (time q) / χ)) - target| -
        (∑ q, |weight q| * ((P U q).error (port q) (time q) / χ)))
    (outside_failure : min 1 (∑ q, (C U q).toCertificate.errorProbability) < 1 - failure) :
    let passes := fun l ↦ 1-failure ≤ μ.real {ω |
      |(∑ q,weight q*likelihood (E l q).observed (player q) χ
        (time q).val.toNNReal ω (port q))-target| ≤ tolerance}
    (L : ℝ≥0∞) ≤ FirstExit.outward passes ∧ FirstExit.outward passes ≤ U := by
  apply FirstExit.bracket _ L U ?_ hU ?_
  · intro l hl hL
    obtain ⟨good,hm,hp,hg⟩ := result_19_22_40_L641 (E l) player H (C l) (P l)
      time port weight hχ target tolerance (inside l hl hL)
    exact (by linarith [inside_failure l hl hL] : 1-failure ≤
      1-min 1 (∑ q,(C l q).toCertificate.errorProbability)).trans
        (hp.trans (measureReal_mono (fun ω hω ↦ hg ω hω)))
  · obtain ⟨good,hm,hp,hg⟩ := result_19_22_41_L641 (E U) player H (C U) (P U)
      time port weight hχ target tolerance outside
    have hs : {ω |
        |(∑ q,weight q*likelihood (E U q).observed (player q) χ
          (time q).val.toNNReal ω (port q))-target| ≤ tolerance} ⊆ goodᶜ := by
      intro ω ht hω
      exact (not_lt_of_ge ht) (hg ω hω)
    have hp' := measureReal_mono (μ := μ) hs
    have hc := probReal_add_probReal_compl (μ := μ) hm
    intro hpass
    change 1-failure ≤ _ at hpass
    linarith

/-- Original state, stopping, preparation and all row bills are retained
on one finite event. In a basin sweep Q may enumerate retention, transition
and ensuing-read certificates separately in both directions. -/
@[clause "19.63" 6 7]
theorem result_full_sweep_event_L641
    (E : Q → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (player : Q → A) (H : Q → ℝ≥0)
    (C : ∀ q, OrdinaryCertificateData (E := E q) (player q) (H q)) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (∑ q,(C q).toCertificate.errorProbability) ≤ μ.real good ∧
      ∀ ω ∈ good,∀ q,ω ∈ (C q).stream ∧
        Nonempty (NativeGeometry (E q) (player q) (H q) ω) ∧
        ((H q) : WithTop ℝ≥0) < (C q).toCertificate.stop ω ∧
        ∀ t ≤ H q,InCertificateBox (C q).X (C q).W (C q).v (C q).R
          ((E q).observed.path (player q) t ω) ∧
          ∀ c,|CountableScopeRepair.CompleteProjection.coordinateInnovation
            (E q) (player q) c t ω| < (C q).allowance c := by
  choose good hm hs hp hg using (fun q ↦ result_19_22_37_L641 (C q))
  have hb : ∀ q,μ.real (good q)ᶜ ≤ (C q).toCertificate.errorProbability := by
    intro q
    have hc := probReal_add_probReal_compl (μ := μ) (hm q)
    linarith [hp q]
  obtain ⟨joint,hjm,_,hj,hjp⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε := 0) (by simp) (fun q ↦ (good q)ᶜ)
    (fun q ↦ (C q).toCertificate.errorProbability) hb
    (Q := fun _ ↦ True) (Filter.Eventually.of_forall (fun _ ↦ trivial))
  refine ⟨joint,hjm,by simpa using hjp,fun ω hω q ↦ ?_⟩
  have hq : ω ∈ good q := not_not.mp ((hj ω hω).2 q)
  exact ⟨hs q hq,hg q ω hq⟩

/-- SM3's exit comparison: if independently verified first-exit brackets
put the first test at most U1 and the second at least L2, with U1 < L2,
their actual outward exits are strictly ordered. The bracket premises
retain the whole-interval native certificates proved above. -/
@[clause "19.63" 7]
theorem result_disjoint_brackets_19_63_7_L641 (passes₁ passes₂ : ℝ≥0 → Prop)
    {U₁ L₂ : ℝ≥0}
    (h₁ : FirstExit.outward passes₁ ≤ (U₁ : ℝ≥0∞))
    (h₂ : (L₂ : ℝ≥0∞) ≤ FirstExit.outward passes₂) (hgap : U₁ < L₂) :
    FirstExit.outward passes₁ < FirstExit.outward passes₂ :=
  lt_of_le_of_lt h₁ (lt_of_lt_of_le (by exact_mod_cast hgap) h₂)

/-- Independently priced sampling uncertainty adds to the state/read
bill, rather than upgrading a finite tube to an exact equality. -/
@[clause "19.63" 7]
theorem result_sampling_bill_19_63_7_L641 {R : Type*} [Fintype R]
    (actual sampled reference : R → ℝ) {eState eSample : ℝ}
    (hs : MarkError.tv actual reference ≤ eState)
    (hm : MarkError.tv reference sampled ≤ eSample) :
    MarkError.tv actual sampled ≤ eState+eSample :=
  (MarkError.tv_triangle actual reference sampled).trans (add_le_add hs hm)

end
end MindFormal.A640Standards

import MindFormal.Example.A617Judgment.EpisodeLikelihoodRead
import MindFormal.Example.A617Judgment.EpisodePresentation
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix Episodes EpisodeFamily
open scoped BigOperators NNReal
variable {Eport Hport : Type*} [Fintype Eport] [Fintype Hport]
    [DecidableEq Eport] [DecidableEq Hport]
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (P : EpisodeFamily.Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround
      B)
    (H : ℝ≥0)


/-- 15.9.47; L620. P: the primitive two-stage episode table, positive
receiver exposures, its labelled native clock and the strict N3/N5 numerical
certificates. H: R3 is the labelled fast-activity, dominant-binding averaged
comparison, not a conditional probability or a supplied acquired state.
C: block inversion and the receiver occupancies give both R3 rows and the
forward exposure derivative with the pair frequency held fixed. The reverse
formula is independent of the preceding evidence. The same constructed
native event retains the all-prefix acquisition and finite likelihood read;
its pairwise row error includes twice N3 plus the explicitly computed finite
matrix gap to R3. Neither exposure, recurrence, writes nor the read price is
silently discarded. The limiting bank is distinguished from the actual row.
All compatible zero transition entries and signed finite acquired rows remain.
No noisy stationary mean or successful acquisition/read event is assumed. -/
@[clause "15.9" 47]
theorem result_15_9_47_L620
    (R : Table Eport Hport) (label : Eport ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (C : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (T : ℝ≥0) (hT : 0 < T) (K : ℕ) (hTK : (T : ℝ) < K)
    (D : AcquisitionCertificate P (presentationGenerator R label) (presentationOccupancy R label)
      T)
    (J : QueryCertificate P (learnedMatrix P (presentationGenerator R label) (presentationOccupancy
      R label) D.U T) (learnedCeiling P (presentationGenerator R label) (presentationOccupancy R
      label) D.U)
      (acquisitionError P (presentationGenerator R label) (presentationOccupancy R label) D.U T
        D.Kw D.X D.bx D.bw D.z) D.bx)
    (hhor : T + J.Lq + J.H ≤ H) (initial e : Fin N)
    (f : ℝ → ℝ) {Lf : ℝ} (hLf : 0 ≤ Lf)
    (hf : ∀ x ∈ Icc (0 : ℝ) J.X, ∀ y ∈ Icc (0 : ℝ) J.X,
      |f x - f y| ≤ Lf * |x - y|) :
    (∀ a h, presentationAssociation R label (amplitude P D.U) P.rate
      (label (.inr h)) (label (.inl a)) =
      amplitude P D.U*R.b*R.π a/((P.rate+R.a)*(P.rate+R.b))*
        (P.rate*R.P a h/R.marginal h+R.a*R.b/(P.rate+R.a+R.b))) ∧
    (∀ h a, presentationAssociation R label (amplitude P D.U) P.rate
      (label (.inl a)) (label (.inr h)) =
      amplitude P D.U*R.a*R.marginal h/(P.rate+R.a+R.b)) ∧
    (∀ a h, HasDerivAt (forwardExposure (amplitude P D.U) R.a R.b P.rate (R.π a) (R.P a h))
      (-amplitude P D.U*R.b*R.π a*P.rate*R.P a h/
        ((P.rate+R.a)*(P.rate+R.b)*(R.marginal h)^2)) (R.marginal h)) ∧
    let F := fun i ↦ closedQuery P.activity.ν P.activity.g (2*P.activity.σ)
      (queryB (1 / 2 - P.activity.g) (learnedMatrix P (presentationGenerator R label)
        (presentationOccupancy R label) D.U T) e)
      (queryC (1 / 2 - P.activity.g) (learnedMatrix P (presentationGenerator R label)
        (presentationOccupancy R label) D.U T) e i) J.H
    let dR := (1 / 2 - P.activity.g)*(PageReductions.Query.rate N P.activity.σ J.M)^2/
      (1-PageReductions.Query.rate N P.activity.σ J.M)*thirdTail P.activity.ν J.H+
      continuationActivityError (N := N) P J.M
        (acquisitionError P (presentationGenerator R label) (presentationOccupancy R label) D.U T
          D.Kw D.X D.bx D.bw D.z)
        (J.Lq+J.H) J.Lq J.X J.K1 J.bq J.bw
    let W := programWorld P B q ((presentationGenerator R label).markLaw q hq hcap) C D.U_pos.le
      J.Lq
      (show 0 < (T : ℝ) from hT) hTK initial e
    let E := experimentWorld P B hB H W
    ∃ S : Set Ω, MeasurableSet S ∧
      1-min 1 (acquisitionPrice P (presentationGenerator R label) (presentationOccupancy R label)
        D.U T D.bx D.bw q D.z+
        PageReductions.Flat.tubePrice N P.sx P.sW J.bq J.bw (J.Lq+J.H)) ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (C.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j-learnedMatrix P (presentationGenerator R
            label) (presentationOccupancy R label) D.U t i j| ≤
            acquisitionError P (presentationGenerator R label) (presentationOccupancy R label) D.U
              T D.Kw D.X D.bx D.bw D.z) ∧
        (∀ i, i ≠ e →
          |mindActivity ((E.supportHistory ω).state (T+J.Lq+J.H)) i-F i| ≤ dR ∧
          |f (mindActivity ((E.supportHistory ω).state (T+J.Lq+J.H)) i)-f (F i)| ≤ Lf*dR) ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ i j k l,
          |(mindRelation ((E.supportHistory ω).state t) i j-
              mindRelation ((E.supportHistory ω).state t) k l)-
            (presentationAssociation R label (amplitude P D.U) P.rate i j-
              presentationAssociation R label (amplitude P D.U) P.rate k l)| ≤
            2*(acquisitionError P (presentationGenerator R label) (presentationOccupancy R label)
              D.U T D.Kw D.X D.bx D.bw D.z+
              ‖fun p : Fin N × Fin N ↦
                learnedMatrix P (presentationGenerator R label) (presentationOccupancy R label) D.U
                  t p.1 p.2-
                  presentationAssociation R label (amplitude P D.U) P.rate p.1 p.2‖) := by
  refine ⟨presentation_forward R label P.rate_pos _,
    presentation_reverse R label P.rate_pos _,
    (fun a h ↦ forward_exposure_derivative _ _ _ _ _ _ (R.marginal_pos h)), ?_⟩
  intro F dR W E
  obtain ⟨S,hS,hp,hpath⟩ := likelihood_read_event P B hB H
    (presentationGenerator R label) (presentation_irreducible R label)
    (presentationOccupancy R label) (presentation_stationary R label)
    (presentation_sum R label) (presentation_positive R label)
    q hq hcap C T hT K hTK D J hhor initial e f hLf hf
  refine ⟨S,hS,hp,?_⟩
  intro ω hω
  obtain ⟨hg,hs,hw,hr⟩ := hpath ω hω
  refine ⟨hg,hs,hw,hr,?_⟩
  intro t ht i j k l
  let G := learnedMatrix P (presentationGenerator R label) (presentationOccupancy R label) D.U t
  let A := presentationAssociation R label (amplitude P D.U) P.rate
  let δ := acquisitionError P (presentationGenerator R label) (presentationOccupancy R label)
    D.U T D.Kw D.X D.bx D.bw D.z
  let Dg := ‖fun p : Fin N × Fin N ↦ G p.1 p.2-A p.1 p.2‖
  have he (a b : Fin N) : |G a b-A a b| ≤ Dg := by
    simpa only [Real.norm_eq_abs] using
      norm_le_pi_norm (fun p : Fin N × Fin N ↦ G p.1 p.2-A p.1 p.2) (a,b)
  have hb (a b : Fin N) : |mindRelation ((E.supportHistory ω).state t) a b-A a b| ≤ δ+Dg :=
    (abs_sub_le _ (G a b) _).trans (add_le_add (hw t ht a b) (he a b))
  have htri := abs_sub_le
    (mindRelation ((E.supportHistory ω).state t) i j-A i j) 0
    (mindRelation ((E.supportHistory ω).state t) k l-A k l)
  simp only [sub_zero,zero_sub,abs_neg] at htri
  have heq : (mindRelation ((E.supportHistory ω).state t) i j-
      mindRelation ((E.supportHistory ω).state t) k l)-(A i j-A k l) =
      (mindRelation ((E.supportHistory ω).state t) i j-A i j)-
        (mindRelation ((E.supportHistory ω).state t) k l-A k l) := by ring
  change |(mindRelation ((E.supportHistory ω).state t) i j-
      mindRelation ((E.supportHistory ω).state t) k l)-(A i j-A k l)| ≤ 2*(δ+Dg)
  rw [heq]
  exact htri.trans (by linarith [hb i j,hb k l])

end
end MindFormal.A617Judgment

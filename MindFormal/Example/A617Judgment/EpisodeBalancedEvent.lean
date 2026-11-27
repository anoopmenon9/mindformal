import MindFormal.Example.A617Judgment.EpisodeBalancedRead
set_option linter.style.header false

/-! All balanced outcome reads and their normalization share one native
acquisition/blank/query event and one cardinal unit. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω Eport Hport : Type*} [MeasurableSpace Ω]
    [Fintype Eport] [Fintype Hport] [Nonempty Eport] [Nonempty Hport]
    {N : ℕ} [NeZero N]
    (P : Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (R : Table Eport Hport) (label : Eport ⊕ Hport ≃ Fin N)

theorem balanced_read_event (hbal : R.Balanced)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (C : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (T : ℝ≥0) (hT : 0 < T) (K : ℕ) (hTK : (T : ℝ) < K)
    (D : AcquisitionCertificate P (presentationGenerator R label)
      (presentationOccupancy R label) T)
    (J : QueryCertificate P
      (learnedMatrix P (presentationGenerator R label) (presentationOccupancy R label) D.U T)
      (learnedCeiling P (presentationGenerator R label) (presentationOccupancy R label) D.U)
      (acquisitionError P (presentationGenerator R label) (presentationOccupancy R label)
        D.U T D.Kw D.X D.bx D.bw D.z) D.bx)
    (hpos : ∀ i j, 0 ≤ learnedMatrix P (presentationGenerator R label)
      (presentationOccupancy R label) D.U T i j)
    (hhor : T + J.Lq + J.H ≤ H) (initial : Fin N) (e : Eport) :
    let G := learnedMatrix P (presentationGenerator R label) (presentationOccupancy R label) D.U T
    let Ex := continuationActivityError (N := N) P J.M
      (acquisitionError P (presentationGenerator R label) (presentationOccupancy R label)
        D.U T D.Kw D.X D.bx D.bw D.z) (J.Lq+J.H) J.Lq J.X J.K1 J.bq J.bw
    let ε := balancedReadError P R label D.U G J.M J.H Ex e
    let s := probabilityUnit (1/2-P.activity.g)
      (R.calibrationCoefficient (amplitude P D.U) P.rate) P.activity.σ
    let W := programWorld P B q ((presentationGenerator R label).markLaw q hq hcap) C
      D.U_pos.le J.Lq (show 0 < (T : ℝ) from hT) hTK initial (label (.inl e))
    let E := experimentWorld P B hB H W
    ∃ S : Set Ω, MeasurableSet S ∧
      1-min 1 (acquisitionPrice P (presentationGenerator R label) (presentationOccupancy R label)
        D.U T D.bx D.bw q D.z+
          PageReductions.Flat.tubePrice N P.sx P.sW J.bq J.bw (J.Lq+J.H)) ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (C.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j-
            learnedMatrix P (presentationGenerator R label)
              (presentationOccupancy R label) D.U t i j| ≤
              acquisitionError P (presentationGenerator R label) (presentationOccupancy R label)
                D.U T D.Kw D.X D.bx D.bw D.z) ∧
        (∀ r ∈ Icc (0 : ℝ) (T+J.Lq+J.H), ∀ i,
          0 ≤ mindActivity ((E.supportHistory ω).state r) i ∧
            mindActivity ((E.supportHistory ω).state r) i ≤ J.X) ∧
        (∀ h, |mindActivity ((E.supportHistory ω).state (T+J.Lq+J.H)) (label (.inr h))/s-
          R.P e h| ≤ ε) ∧
        |(∑ h, mindActivity ((E.supportHistory ω).state (T+J.Lq+J.H)) (label (.inr h))/s)-1| ≤
          (Fintype.card Hport : ℝ)*ε := by
  intro G Ex ε s W E
  obtain ⟨S,hS,hp,hpoint⟩ := rest_likelihood_event P B hB H
    (presentationGenerator R label) (presentation_irreducible R label)
    (presentationOccupancy R label) (presentation_stationary R label)
    (presentation_sum R label) (presentation_positive R label) q hq hcap C T hT K hTK D J hhor
    initial (label (.inl e))
  refine ⟨S,hS,hp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,happrox,hact,hread⟩ := hpoint ω hω
  have hr (h : Hport) :
      |mindActivity ((E.supportHistory ω).state (T+J.Lq+J.H)) (label (.inr h))/s-R.P e h| ≤ ε := by
    have hne : label (.inr h) ≠ label (.inl e) := by
      intro hh
      have hbad := label.injective hh
      cases hbad
    exact balanced_port_error P R label hbal D.amplitude_pos J.cutoff G hpos
      J.M J.H Ex e h _ (hread _ hne)
  exact ⟨hg,hsimple,happrox,hact,hr,R.normalization_error e _ ε hr⟩

end
end MindFormal.A617Judgment.EpisodeFamily

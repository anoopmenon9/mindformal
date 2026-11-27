import MindFormal.Example.A617Judgment.EpisodeLikelihoodEvent
import MindFormal.Example.A617Judgment.EpisodeQueryBounds
set_option linter.style.header false

/-! The likelihood instrument is only required to be Lipschitz on its
computed activity enclosure. Its numerical error is obtained on the native event. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (P : Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0)

theorem likelihood_read_event
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (C : ClockRealization B q (Q.markLaw q hq hcap))
    (T : ℝ≥0) (hT : 0 < T) (K : ℕ) (hTK : (T : ℝ) < K)
    (D : AcquisitionCertificate P Q d T)
    (J : QueryCertificate P (learnedMatrix P Q d D.U T) (learnedCeiling P Q d D.U)
      (acquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z) D.bx)
    (hhor : T + J.Lq + J.H ≤ H) (initial e : Fin N)
    (f : ℝ → ℝ) {Lf : ℝ} (hLf : 0 ≤ Lf)
    (hf : ∀ x ∈ Icc (0 : ℝ) J.X, ∀ y ∈ Icc (0 : ℝ) J.X,
      |f x - f y| ≤ Lf * |x - y|) :
    let F := fun i ↦ closedQuery P.activity.ν P.activity.g (2*P.activity.σ)
      (queryB (1 / 2 - P.activity.g) (learnedMatrix P Q d D.U T) e)
      (queryC (1 / 2 - P.activity.g) (learnedMatrix P Q d D.U T) e i) J.H
    let dR := (1 / 2 - P.activity.g)*(PageReductions.Query.rate N P.activity.σ J.M)^2/
      (1-PageReductions.Query.rate N P.activity.σ J.M)*thirdTail P.activity.ν J.H+
      continuationActivityError (N := N) P J.M
        (acquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z)
        (J.Lq+J.H) J.Lq J.X J.K1 J.bq J.bw
    let W := programWorld P B q (Q.markLaw q hq hcap) C D.U_pos.le J.Lq
      (show 0 < (T : ℝ) from hT) hTK initial e
    let E := experimentWorld P B hB H W
    ∃ S : Set Ω, MeasurableSet S ∧
      1-min 1 (acquisitionPrice P Q d D.U T D.bx D.bw q D.z+
        PageReductions.Flat.tubePrice N P.sx P.sW J.bq J.bw (J.Lq+J.H)) ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (C.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j-learnedMatrix P Q d D.U t i j| ≤
            acquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z) ∧
        (∀ i, i ≠ e →
          |mindActivity ((E.supportHistory ω).state (T+J.Lq+J.H)) i-F i| ≤ dR ∧
          |f (mindActivity ((E.supportHistory ω).state (T+J.Lq+J.H)) i)-f (F i)| ≤ Lf*dR) := by
  intro F dR W E
  obtain ⟨S,hS,hp,hpath⟩ := likelihood_event P B hB H Q hir d hd hds hdpos
    q hq hcap C T hT K hTK D J hhor initial e
  refine ⟨S,hS,hp,?_⟩
  intro ω hω
  obtain ⟨hg,hs,hw,hx,he⟩ := hpath ω hω
  refine ⟨hg,hs,hw,?_⟩
  intro i hie
  have herr : |mindActivity ((E.supportHistory ω).state (T+J.Lq+J.H)) i-F i| ≤ dR := he i hie
  refine ⟨herr,?_⟩
  have hactual := hx (T+J.Lq+J.H) ⟨by positivity,le_rfl⟩ i
  have hcompare := closedQuery_bounds P.activity.ν_pos P.activity.σ_pos P.activity.g_pos
    J.cutoff J.M_nonneg J.H.coe_nonneg (learnedMatrix P Q d D.U T) e i hie
    J.row_bound J.query_contract
  have hupper : 1-P.activity.g ≤ J.X := by
    linarith [J.activity_cap,D.bx_pos,J.bq_pos]
  exact (hf _ hactual _ ⟨hcompare.1,hcompare.2.trans hupper⟩).trans
    (mul_le_mul_of_nonneg_left herr hLf)

end
end MindFormal.A617Judgment.EpisodeFamily

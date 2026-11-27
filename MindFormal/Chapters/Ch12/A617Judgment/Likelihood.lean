import MindFormal.Example.A617Judgment.EpisodeLikelihoodRead
import MindFormal.Example.A617Judgment.EpisodeLikelihoodComparison
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix Episodes EpisodeFamily
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (P : EpisodeFamily.Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0)


/-- 15.9.49; L620. P: NC1's actual finite episode clock on the original
completed Brownian ground, positive neutral-family parameters, zero entering
state, and the strict finite numerical N3/N5 certificates. H: the stationary
finite-chain data and a read Lipschitz on its computed activity enclosure;
no acquisition event, learned row, successful read or noise mean is assumed.
C: N2's full averaged matrix exponential; N4's constructed frozen trajectory,
unique rest, signed/clipped closed second iterate, finite remainder and
settling cost; N3/N5's one measurable native acquisition/read event with
all-prefix relation enclosure and the complete finite failure/error bill.
All II/III writers, positive original innovations and causal world continue
through blank and query without reset. The averaged matrix is a comparison,
not the mean of the recurrent learner. The general finite generator includes
N1's two-stage episode generator, without restricting its temporal order.
The read holds for every non-evidence content and every declared instrument.
Value innovations remain live and decoupled from this particular error bill. -/
@[clause "15.9" 49]
theorem result_15_9_49_L620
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
    FrozenLikelihood P (learnedMatrix P Q d D.U T) J.M J.H e ∧
    (∀ i, learnedMatrix P Q d D.U T i =
      (1-NormedSpace.exp ((-P.m*T) •
        rowMatrix Q d P.activity.ν P.rate (amplitude P D.U) P.β i)) *ᵥ
      ((rowMatrix Q d P.activity.ν P.rate (amplitude P D.U) P.β i)⁻¹ *ᵥ
        rowForce Q d P.activity.ν P.rate (amplitude P D.U) D.U P.β i)) ∧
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
  refine ⟨frozen_likelihood P _ J.M_nonneg J.H e J.cutoff J.row_bound J.query_contract,
    (fun i ↦ learnedMatrix_closed P Q hir d hd hds hdpos D.amplitude_pos q hq hcap T i), ?_⟩
  exact likelihood_read_event P B hB H Q hir d hd hds hdpos q hq hcap C
    T hT K hTK D J hhor initial e f hLf hf

end
end MindFormal.A617Judgment

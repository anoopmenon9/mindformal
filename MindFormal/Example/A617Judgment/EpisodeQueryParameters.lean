import MindFormal.Example.A617Judgment.EpisodeAcquisitionParameters
import MindFormal.Example.A617Judgment.EpisodeRelation
set_option linter.style.header false

/-! The numerical continuation certificate contains only N5's declared
parameters and strict inequalities, with no native path or event as a field. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped NNReal BigOperators
variable {N : ℕ}

def continuationMatrixError (P : Parameters) (δ Dq X K1 bw : ℝ) : ℝ :=
  δ+P.m*Dq*force (flat (N := N) P) P.activity.σ X K1+bw

def blankError (P : Parameters) (Lq X K1 bq : ℝ) : ℝ :=
  X*Real.exp (-P.activity.ν*(1-N*K1/P.activity.σ)*Lq)+2*bq/(1-N*K1/P.activity.σ)

def continuationActivityError (P : Parameters) (M δ Dq Lq X K1 bq bw : ℝ) : ℝ :=
  (blankError (N := N) P Lq X K1 bq+
    N*(N+1)*X*continuationMatrixError (N := N) P δ Dq X K1 bw/P.activity.σ+4*bq)/
      (1-rate N P.activity.σ M)

structure QueryCertificate (P : Parameters) (G : Fin N → Fin N → ℝ)
    (Kbar δ bx : ℝ) where
  Lq : ℝ≥0
  H : ℝ≥0
  bq : ℝ
  bw : ℝ
  X : ℝ
  K1 : ℝ
  M : ℝ
  duration_pos : 0 < Lq+H
  bq_pos : 0 < bq
  bw_pos : 0 < bw
  K1_pos : 0 < K1
  M_nonneg : 0 ≤ M
  activity_cap : 1-P.activity.g+2*(bx+bq) < X
  quiet_cap : X < 2
  cutoff : P.activity.g < 1 / 2
  blank_contract : N*K1/P.activity.σ < 1
  row_bound : ∀ i, ∑ j, |G i j| ≤ M
  query_contract : rate N P.activity.σ M < 1
  relation_cap : Kbar+continuationMatrixError (N := N) P δ (Lq+H) X K1 bw < K1

end
end MindFormal.A617Judgment.EpisodeFamily

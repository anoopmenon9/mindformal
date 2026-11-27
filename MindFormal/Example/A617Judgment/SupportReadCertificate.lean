import MindFormal.Example.A617Judgment.SupportCertificate
import MindFormal.Example.A617Judgment.SupportContinuation
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set Episodes
open scoped NNReal
variable {d : ℕ} [NeZero d]

omit [NeZero d]

/-- The separately scoped finite SH4 blank/read tests. These fields
involve primitive constants and the computed averaged bank only. -/
structure ReadCertificate (P : Parameters d) (D : Curriculum P)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (T Lb H : ℝ≥0) (background : ℝ)
    (C : AcquisitionCertificate P D Q π T) where
  Qu : ℝ
  bxB : ℝ
  bwB : ℝ
  bvB : ℝ
  bxQ : ℝ
  bwQ : ℝ
  bvQ : ℝ
  Qu_one : 1 ≤ Qu
  background_le : background/P.ε ≤ Qu
  bxB_pos : 0 < bxB
  bwB_pos : 0 < bwB
  bvB_pos : 0 < bvB
  bxQ_pos : 0 < bxQ
  bwQ_pos : 0 < bwQ
  bvQ_pos : 0 < bvQ
  blank_contraction : P.blankRate C.K < 1
  blank_activity : 1-P.activity.g+2*C.bx+2*bxB < C.X
  query_activity : max (P.blankError C.X C.K bxB Lb) (1-P.activity.g)+2*bxQ < C.X
  relation_close : C.Kbar+(C.error+P.blankRelationError C.X C.K bxB bwB Lb+
    H*P.queryRelationRate C.X C.K (P.R*Qu)+bwQ) < C.K
  value_close : C.Vbar+(C.error+P.blankValueError C.X C.K C.V bxB bvB Lb+
    H*P.queryValueRate C.X C.V+bvQ) < C.V

namespace ReadCertificate
variable {P : Parameters d} {D : Curriculum P} {Q : Generator (Fin d)} {π : Fin d → ℝ}
    {T Lb H : ℝ≥0} {background : ℝ} {C : AcquisitionCertificate P D Q π T}
    (J : ReadCertificate P D Q π T Lb H background C)

def relationError : ℝ := C.error+P.blankRelationError C.X C.K J.bxB J.bwB Lb+
  H*P.queryRelationRate C.X C.K (P.R*J.Qu)+J.bwQ
def valueError : ℝ := C.error+P.blankValueError C.X C.K C.V J.bxB J.bvB Lb+
  H*P.queryValueRate C.X C.V+J.bvQ
def targetError : ℝ := (d+3+1)/(P.activity.σ/P.R)*
  (J.Qu*J.valueError+(d+3)*C.K*C.X/P.R)
def activityError : ℝ := P.blankError C.X C.K J.bxB Lb+J.targetError+2*J.bxQ
def scoreError : ℝ := J.activityError+P.cv*J.valueError

end ReadCertificate
end
end MindFormal.A617Judgment.SupportLearning

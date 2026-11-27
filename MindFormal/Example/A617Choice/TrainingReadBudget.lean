import MindFormal.Example.A617Choice.TrainingCertificate
import MindFormal.Example.A617Choice.TrainingQueryBounds
import MindFormal.Example.A617Choice.TrainingPhaseNoise

set_option linter.style.header false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set A617Judgment.Episodes
open scoped NNReal
variable {d : ℕ} {P : Parameters d} {reward : Fin 2 → Fin d → ℝ}
  {Q : Generator (Fin d)} {π : Fin d → ℝ} {T : ℝ}

/-- Primitive lengths, delivered inputs and original excursion allowances
for the continuing blank/query. No native state or event is supplied. -/
structure ReadData (C : TrainingCertificate P reward Q π T) where
  blank : ℝ≥0
  query : ℝ≥0
  εR : ℝ
  Uq : ℝ
  bxB : ℝ
  bwB : ℝ
  bvB : ℝ
  bxQ : ℝ
  bwQ : ℝ
  bvQ : ℝ
  blank_pos : 0 < blank
  query_pos : 0 < query
  εR_pos : 0 < εR
  Uq_nonneg : 0 ≤ Uq
  bxB_pos : 0 < bxB
  bwB_pos : 0 < bwB
  bvB_pos : 0 < bvB
  bxQ_pos : 0 < bxQ
  bwQ_pos : 0 < bwQ
  bvQ_pos : 0 < bvQ

namespace ReadData
variable {C : TrainingCertificate P reward Q π T} (R : ReadData C)

def extra : ℝ := P.dp * R.εR + C.εA
def blankDrive : ℝ := R.extra * (P.ε₀ + P.L) + P.εF
def queryDrive : ℝ := R.Uq * (P.ε₀ + P.L) + R.blankDrive
def delivered : ℝ := R.εR + C.εA / P.dp
def ΔWB : ℝ := C.error + R.blank * relationBound P C.X C.K R.blankDrive + R.bwB
def ΔvB : ℝ := C.error + R.blank * phaseValueBound P C.X C.V R.delivered + R.bvB
def ΔW : ℝ := R.ΔWB + R.query * relationBound P C.X C.K R.queryDrive + R.bwQ
def Δv : ℝ := R.ΔvB + R.query * phaseValueBound P C.X C.V R.delivered + R.bvQ
def cleared (t : ℝ) : ℝ := blankError P C.X C.K R.blankDrive R.bxB t
def targetError : ℝ := (d + 3 + 1 : ℝ) / P.base.activity.σ *
  (R.Uq * R.Δv + R.blankDrive + (d + 3 : ℝ) * C.K * C.X)
def scoreError : ℝ := R.cleared R.blank + R.targetError + 2 * P.γ * R.Δv
def deterministicError : ℝ := R.scoreError + 2 * R.bxQ
def failure (q : ℝ≥0) : ℝ := min 1 (C.price q +
  phaseNoisePrice P R.blank R.bxB R.bwB R.bvB +
  phaseNoisePrice P R.query R.bxQ R.bwQ R.bvQ)

theorem primitive_nonnegative :
    0 ≤ R.extra ∧ 0 ≤ R.blankDrive ∧ 0 ≤ R.queryDrive ∧ 0 ≤ R.delivered := by
  have hdp := P.dp_pos
  have hε := P.ε₀_pos
  have hL := P.L_pos
  have hF := P.εF_pos
  have hA := C.εA_pos
  have hR := R.εR_pos
  have hU := R.Uq_nonneg
  dsimp [extra, blankDrive, queryDrive, delivered]
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

end ReadData

/-- The printed RT1.14--15 cap and pool tests are numerical tests on the
computed reference. They do not assume a successful continuation. -/
structure ReadCertificate (C : TrainingCertificate P reward Q π T) where
  data : ReadData C
  blank_activity : 1 - P.base.activity.g + 2 * C.bx + 2 * data.bxB ≤ C.X
  query_activity : max (data.cleared data.blank) (1 - P.base.activity.g) + 2 * data.bxQ ≤ C.X
  pool : blankRate P C.K < 1
  relation_close : C.Kbar + data.ΔW < C.K
  value_close : C.Vbar + data.Δv < C.V

end
end MindFormal.A617Choice.TrainingFamily

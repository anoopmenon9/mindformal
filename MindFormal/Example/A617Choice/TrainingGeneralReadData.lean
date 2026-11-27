import MindFormal.Example.A617Choice.TrainingGeneralCertificate
import MindFormal.Example.A617Choice.TrainingReadBudget
import MindFormal.Tools.A617Choice.TrainingReadScale

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set A617Judgment.Episodes
open scoped NNReal
variable {d : ℕ} {P : Parameters d} {reward : Fin 2 → Fin d → ℝ}
  {Q : Generator (Fin d)} {π : Fin d → ℝ} {T : ℝ}

/-- Positive phase widths and deliveries used in the numerical tuning. -/
def smallReadData (C : TrainingCertificate P reward Q π T) {t : ℝ} (ht : 0 < t)
    (blank query : ℝ≥0) (hb : 0 < blank) (hq : 0 < query)
    (Uq : ℝ) (hUq : 0 ≤ Uq) : ReadData C where
  blank := blank
  query := query
  εR := t
  Uq := Uq
  bxB := t
  bwB := t
  bvB := t
  bxQ := t
  bwQ := t
  bvQ := t
  blank_pos := hb
  query_pos := hq
  εR_pos := ht
  Uq_nonneg := hUq
  bxB_pos := ht
  bwB_pos := ht
  bvB_pos := ht
  bxQ_pos := ht
  bwQ_pos := ht
  bvQ_pos := ht

namespace General
variable {A ε L σ η γ s t : ℝ} (hA : 0 < A) (hA1 : A < 1)
    (hε : 0 < ε) (hL : 0 < L) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ)
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1)
local notation "P" => parameters (d := d) A ε L σ η γ s t
  hA hA1 hε hL hσ hη hγ hs ht ht1

set_option maxHeartbeats 800000 in
-- Elaborating the full finite native records requires this budget.
/-- The numerical continuation bill is exactly the native bill, including
both value kinds, all returns, and both phase lengths. -/
theorem smallReadData_formulas (C : TrainingCertificate P reward Q π T)
    (hCA : C.εA = t ^ 2) (blank query : ℝ≥0) (hb : 0 < blank) (hq : 0 < query)
    (Uq : ℝ) (hUq : 0 ≤ Uq) :
    let R := smallReadData C ht blank query hb hq Uq hUq
    let S : Training.ReadScale d :=
      ⟨ε, L, σ, η, γ, C.X, C.K, C.V, blank, query, Uq⟩
    R.ΔW = S.ΔW C.error t ∧ R.Δv = S.Δv C.error t ∧
      (∀ a, R.cleared a = S.cleared t a) ∧ R.deterministicError = S.error C.error t := by
  intro R S
  have hEB : R.blankDrive = S.blankDrive t := by
    change ((P).dp * t + C.εA) * ((P).ε₀ + (P).L) + (P).εF = _
    rw [hCA]
    dsimp [parameters, scaledParameters, S, Training.ReadScale.blankDrive]
    ring
  have hEQ : R.queryDrive = S.queryDrive t := by
    change Uq * (ε + L) + R.blankDrive = _
    rw [hEB]
    rfl
  have hD : R.delivered = 2 * t := by
    change t + C.εA / t = 2 * t
    rw [hCA]
    field_simp
    ring
  have hKW (E : ℝ) : relationBound P C.X C.K E = S.relationBound t E := by
    dsimp [relationBound, parameters, scaledParameters, S, Training.ReadScale.relationBound]
    ring
  have hKv : phaseValueBound P C.X C.V R.delivered = S.valueBound t := by
    rw [hD]
    dsimp [phaseValueBound, valueBound, parameters, scaledParameters, mind, S,
      Training.ReadScale.valueBound]
    congr 1 <;> ring
  have hW : R.ΔW = S.ΔW C.error t := by
    change C.error + (blank : ℝ) * relationBound P C.X C.K R.blankDrive + t +
      (query : ℝ) * relationBound P C.X C.K R.queryDrive + t = _
    rw [hEB, hEQ, hKW, hKW]
    rfl
  have hv : R.Δv = S.Δv C.error t := by
    change C.error + (blank : ℝ) * phaseValueBound P C.X C.V R.delivered + t +
      (query : ℝ) * phaseValueBound P C.X C.V R.delivered + t = _
    rw [hKv]
    rfl
  have hc (a : ℝ) : R.cleared a = S.cleared t a := by
    change blankError P C.X C.K R.blankDrive t a = _
    rw [hEB]
    dsimp [blankError, blankRate, parameters, scaledParameters, S,
      Training.ReadScale.cleared, Training.ReadScale.rate]
    simp only [neg_mul, one_mul]
  refine ⟨hW, hv, hc, ?_⟩
  change R.cleared blank + R.targetError + 2 * γ * R.Δv + 2 * t = _
  rw [hc, hv]
  change S.cleared t blank +
    (d + 3 + 1 : ℝ) / σ * (Uq * R.Δv + R.blankDrive + (d + 3 : ℝ) * C.K * C.X) +
      2 * γ * S.Δv C.error t + 2 * t = _
  rw [hv, hEB]
  rfl

end General
end
end MindFormal.A617Choice.TrainingFamily

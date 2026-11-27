import MindFormal.Example.A617Choice.TrainingGeneralReadData
import MindFormal.Example.A617Choice.TrainingReadNoisePrice
import MindFormal.Tools.A617Choice.TrainingReadTests

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.General
noncomputable section
open Set A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

set_option maxHeartbeats 2400000 in
-- Elaborating the full finite native records requires this budget.
/-- Common finite native training and continuation certificates with any
positive accuracy and failure budgets. All four arrays start from zero
in their later experiment; this theorem chooses only primitive parameters
and numerical tests on their computed references. -/
theorem finite_read_certificates {J : Type*} [Finite J]
    {A ε η γ D σstar Qu δ tol bmin p q : ℝ}
    (hA : 0 < A) (hA1 : A < 1) (hε : 0 < ε) (hη : 0 < η) (hγ : 0 < γ)
    (hD : 0 ≤ D) (hσstar : 0 < σstar) (hQu : 0 ≤ Qu)
    (hδ : 0 < δ) (htol : 0 < tol) (hbmin : 0 < bmin) (hp : 0 < p) (hq : 0 ≤ q)
    (query : ℝ≥0) (hquery : 0 < query) (reward : J → Fin 2 → Fin d → ℝ)
    (hr : ∀ j b i, 0 ≤ reward j b i ∧ reward j b i ≤ D) :
    ∃ L : ℝ, ∃ hL : 0 < L, ∃ σ : ℝ, ∃ hσ : 0 < σ,
    ∃ t : ℝ, ∃ ht : 0 < t, ∃ ht1 : t < 1, ∃ s : ℝ, ∃ hs : 0 < s,
    ∃ blank : ℝ≥0, 1 < (blank : ℝ) ∧
      let P := parameters (d := d) A ε L σ η γ s t hA hA1 hε hL hσ hη hγ hs ht ht1
      ∃ C : (j : J) → TrainingCertificate P (reward j) (Training.resetGenerator q hq)
          (fun _ ↦ 1 / (d : ℝ)) (1 / t ^ 4),
      ∃ S : (j : J) → ReadCertificate (C j), ∀ j,
        (C j).U = 1 / t ∧ (C j).εA = t ^ 2 ∧ (C j).error < δ ∧
        (S j).data.blank = blank ∧ (S j).data.query = query ∧
        (S j).data.Uq = σ / σstar * Qu ∧ (S j).data.εR = t ∧
        (S j).data.deterministicError < tol ∧
        (S j).data.cleared ((blank : ℝ) - 1) + 2 * γ * (S j).data.Δv < bmin ∧
        (S j).data.failure q.toNNReal < p := by
  let Q := Training.resetGenerator q hq (I := Fin d)
  let π : Fin d → ℝ := fun _ ↦ 1 / (d : ℝ)
  obtain ⟨M, σ, lb, t, hM, hσ, hlb, ht, ht1, hpool, hx, hsat, hj⟩ :=
    Training.GeneralTuning.finite_read_tests (σstar := σstar) (Qu := Qu)
      hA1 hε hδ htol hbmin (half_pos hp) query reward Q π q
  let L := D / A + M + 1
  let K := M + 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; linarith only [hM]
  let blank : ℝ≥0 := ⟨lb, (by linarith only [hlb] : 0 < lb).le⟩
  have hb : 0 < blank := by change 0 < lb; linarith only [hlb]
  have hDL : D / A ≤ L := by dsimp [L]; linarith only [hM]
  obtain ⟨s, hs, hn⟩ := finite_read_noise_price (d := d) ht (by positivity : 0 < 1 / t ^ 4)
    (half_pos hp) blank query hb hquery
  let P := parameters (d := d) A ε L σ η γ s t hA hA1 hε hL hσ hη hγ hs ht ht1
  let C := fun j ↦ certificateOfScaledTests hA hA1 hε hL hσ hη hγ hs ht ht1 hq
    (reward j) hD (by norm_num : (0 : ℝ) ≤ 1) hK hK hM.le (hr j) hx.le
    (by simpa only [mul_one] using hsat) hDL (hj j).1.le
    (by have hh := (hj j).2.1.trans_le (min_le_right _ _); dsimp [K]; linarith only [hh])
    (by have hh := (hj j).2.1.trans_le (min_le_right _ _); dsimp [K]; linarith only [hh])
  let R := fun j ↦ smallReadData (C j) ht blank query hb hquery
    (σ / σstar * Qu) (mul_nonneg (div_nonneg hσ.le hσstar.le) hQu)
  let B : Training.ReadScale d :=
    ⟨ε, L, σ, η, γ, 1, K, K, lb, query, σ / σstar * Qu⟩
  have he (j : J) : (C j).error =
      Training.GeneralTuning.error A ε L σ η D 1 K K (reward j) Q π t := by
    change acquisitionError P (reward j) Q π
      ((block P (1 / t)).prefixAllowance (reward j) Q π P.base.activity.ν
        (1 - P.base.activity.g) (fun _ ↦ t))
      (1 / t ^ 4) (1 / t) D (t ^ 2) (t ^ 2 / t) 1 K K t t t = _
    rw [show t ^ 2 / t = t by field_simp]
    exact scaled_error hA hA1 hε hL hσ hη hγ hs ht ht1 (reward j) Q π D 1 K K
  have hf (j : J) :
      (R j).ΔW = B.ΔW ((C j).error) t ∧ (R j).Δv = B.Δv ((C j).error) t ∧
        (∀ a, (R j).cleared a = B.cleared t a) ∧
        (R j).deterministicError = B.error ((C j).error) t :=
    smallReadData_formulas hA hA1 hε hL hσ hη hγ hs ht ht1 (C j) rfl
      blank query hb hquery (σ / σstar * Qu)
      (mul_nonneg (div_nonneg hσ.le hσstar.le) hQu)
  have hready (j : J) : Training.GeneralTuning.Ready B A bmin tol ((C j).error) t := by
    rw [he j]
    exact (hj j).2.2.2
  let S : (j : J) → ReadCertificate (C j) := fun j ↦ {
    data := R j
    blank_activity := by
      change 1 - (1 - A) + 2 * t + 2 * t ≤ 1
      linarith only [(hready j).1]
    query_activity := by
      change max ((R j).cleared lb) (1 - (1 - A)) + 2 * t ≤ 1
      rw [(hf j).2.2.1]
      simpa only [sub_sub_cancel] using (hready j).2.1.le
    pool := hpool
    relation_close := by
      change M + (R j).ΔW < M + 2
      rw [(hf j).1]
      linarith only [(hready j).2.2.1]
    value_close := by
      change M + (R j).Δv < M + 2
      rw [(hf j).2.1]
      linarith only [(hready j).2.2.2.1] }
  refine ⟨L, hL, σ, hσ, t, ht, ht1, s, hs, blank, hlb, C, S, fun j ↦
    ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩⟩
  · rw [he j]
    exact (hj j).2.1.trans_le (min_le_left _ _)
  · change (R j).deterministicError < tol
    rw [(hf j).2.2.2]
    exact (hready j).2.2.2.2.1
  · change (R j).cleared (lb - 1) + 2 * γ * (R j).Δv < bmin
    rw [(hf j).2.2.1, (hf j).2.1]
    exact (hready j).2.2.2.2.2
  · have hnoise := hn P rfl
    have hocc : (block P (1 / t)).occupationFailure (reward j) Q π P.base.activity.ν
        (1 - P.base.activity.g) (1 / t ^ 4) q.toNNReal (fun _ ↦ t) < p / 2 := by
      rw [scaled_occupation_price hA hA1 hε hL hσ hη hγ hs ht ht1,
        Real.coe_toNNReal q hq]
      exact (hj j).2.2.1
    change min 1 ((C j).price q.toNNReal + phaseNoisePrice P blank t t t +
      phaseNoisePrice P query t t t) < p
    apply (min_le_right _ _).trans_lt
    have htrain := min_le_right (1 : ℝ)
      ((block P (1 / t)).occupationFailure (reward j) Q π P.base.activity.ν
        (1 - P.base.activity.g) (1 / t ^ 4) q.toNNReal (fun _ ↦ t) +
        trainingNoisePrice P (1 / t ^ 4) t t t)
    change (C j).price q.toNNReal ≤ _ at htrain
    have hsum := add_lt_add hocc hnoise
    rw [show p / 2 + p / 2 = p by ring] at hsum
    apply lt_of_le_of_lt ?_ hsum
    simpa only [add_assoc] using
      add_le_add htrain (le_refl (phaseNoisePrice P blank t t t + phaseNoisePrice P query t t t))

end
end MindFormal.A617Choice.TrainingFamily.General

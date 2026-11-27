import MindFormal.Chapters.Ch08.A695LearningValue.DirectPulse
import MindFormal.Chapters.Ch08.A695LearningValue.DirectEvent
import MindFormal.Example.A695LearningValue.ValueNative

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.ValueDelay
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open Direct
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} {he : 0 < epsilon}
    {B : GroupSources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) he) hB}

def error (eta : ℝ) : ℝ := valueError eta 1 1 1
  (activityRadius (1 / 10000000000) (1 / 10) 1 (1 / 100000000000)) 1 1 (1 / 100000000000) 4

def rate (b : Fin 2) : ℝ := if b = 0 then 1 / 32 else 1 / 2

theorem eta_eq (b : Fin 2) : nativeData.η b = rate b := native_parameters.2.2.2.2 b

set_option maxHeartbeats 1200000 in
-- Native coefficient, initial-state and receipt identifications are kept explicit.
/-- The direct certificate on either constructed native delay arm. -/
theorem read_event (L : r.Regulator) (hmax : epsilon ≤ 1 / 1000000000000) (a : Fin 2) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 24 * Real.exp (-50) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ b i,
        |mindValue ((complete L).observed.path a 1 ω) i b () -
          delayValue (rate b) (4 * rate b) (delay a)| ≤ error (rate b) := by
  let E := complete L
  have hinit : ∀ᵐ ω ∂μ,
      (∀ i, mindActivity (E.observed.path a 0 ω) i = 0) ∧
      (∀ i b τ, mindValue (E.observed.path a 0 ω) i b τ = 0) ∧
      (∀ i, mindTrace (E.observed.path a 0 ω) i () ≤ 1) := by
    filter_upwards [r.initial] with ω h0
    change (∀ i, mindActivity (r.path a 0 ω) i = 0) ∧
      (∀ i b τ, mindValue (r.path a 0 ω) i b τ = 0) ∧
      (∀ i, mindTrace (r.path a 0 ω) i () ≤ 1)
    rw [h0 a]
    exact ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ le_rfl⟩
  have hk : ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ b,
      (E.observed.member a).drift.reward (E.observed.input t.toNNReal ω a) b = pulse (delay a) t := by
    filter_upwards [] with ω t ht b
    change nativeData.reward (r.rawInput t.toNNReal ω a) b = _
    rw [native_reward, actual_stream t.toNNReal t.toNNReal le_rfl ω]
    fin_cases b <;> change pulse (delay a) (t.toNNReal : ℝ) = pulse (delay a) t <;>
      rw [Real.coe_toNNReal t ht.1]
  have hrow : ENNReal.ofReal (epsilon ^ 2) ≤ ENNReal.ofReal ((1 / 1000000000000 : ℝ) ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ he.le hmax 2)
  obtain ⟨good, hgm, hmass, hgood⟩ := direct_value_event E a (floor_only L) 1 (by norm_num)
    (zx := 1 / 100000000000) (zv := 1 / 100000000000)
    (Gx := 1 / 1000000000000) (Gv := 1 / 1000000000000) (Fmax := 1) (Kmax := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s _ ↦ native_presence s) native_presence_derivative native_response hinit
    (fun _ ↦ pulse (delay a)) (fun _ ↦ pulse_integrable _ _) hk
    (fun _ t _ ↦ by rw [abs_of_nonneg (pulse_bounds _ t).1]; exact (pulse_bounds _ t).2)
    (.of_forall fun ω t _ i ↦ (activity_row a he.le _ i).le.trans hrow)
    (.of_forall fun ω t _ i b τ ↦ by cases τ; exact (value_row a he.le _ i b).le.trans hrow)
    r.initial
  refine ⟨good, hgm, ?_, ?_⟩
  · norm_num only [Nat.cast_ofNat, Fintype.card_unique, one_mul, mul_one] at hmass
    norm_num at hmass
    linarith
  · intro ω hω b i
    have h0 := (hgood ω hω).1
    have hv := (hgood ω hω).2 b () 1 (by norm_num) i
    have hone : (1 : ℝ).toNNReal = (1 : ℝ≥0) := by norm_num
    dsimp only at hv
    simp only [hone, NNReal.coe_one] at hv
    change |mindValue (r.path a 1 ω) i b () - nativeData.η b *
      mindTrace (r.path a 0 ω) i () * fadingScalar (nativeData.rate ())
        (nativeData.η b * (nativeData.rate () + (nativeData.τ ())⁻¹) *
          (∑ j, mindTrace (r.path a 0 ω) j () ^ 2) / (2 * nativeData.rate ()))
          (pulse (delay a)) 1| ≤
      valueError (nativeData.η b) (nativeData.rate ()) (nativeData.τ ()) 1
        (activityRadius nativeData.activity.ν nativeData.activity.g 1 (1 / 100000000000))
        1 1 (1 / 100000000000) 4 at hv
    rw [h0 a, native_parameters.1, native_parameters.2.1, native_parameters.2.2.1,
      native_parameters.2.2.2.1, eta_eq] at hv
    norm_num only [group, mindTrace, start, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one, inv_one] at hv
    have hchi : rate b * 2 * 4 / 2 = 4 * rate b := by ring
    rw [hchi, fading_delay_value (rate b) (4 * rate b) (delay a)
      (by unfold delay; split_ifs <;> norm_num) (by unfold delay; split_ifs <;> norm_num)] at hv
    exact hv

end
end MindFormal.A695LearningValue.ValueDelay

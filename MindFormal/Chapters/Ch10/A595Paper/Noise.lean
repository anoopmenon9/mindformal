import MindFormal.Chapters.Ch10.A595Paper.NativeBlock
import MindFormal.Run.A595Paper.NativeCut

set_option linter.style.header false

/-! The CR0 selected-row conditional innovation bill. Constant loading
identifies the original own driver with its original Brownian sources.
Only N activity and N² relation rows are priced. Values stay live and
unbounded. Native cuts are proved stopping times by the existing run. -/
namespace MindFormal.A595Paper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open Logic.L82.Paper
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

def ordinaryConstant (P : ComputationalParameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N))
    (hmind : E.mind = P.mind) : ConstantInstanceNoise E.mind :=
  ⟨PageFamily.matrix P.σ, fun z ↦ by rw [hmind]; rfl⟩

def ordinarySumPrice (N : ℕ) (K σ : ℝ) : ℝ :=
  2 * N * Real.exp (-((activityNoiseRoom N) ^ 2 / (2 * σ ^ 2))) +
    2 * (N : ℝ) ^ 2 * Real.exp (-((relationNoiseRoom N K) ^ 2 / (2 * σ ^ 2)))

theorem ordinary_sum_price {N : ℕ} (hN : 4 ≤ N) {K : ℝ} (hK : 0 < K) :
    ordinarySumPrice N K (ordinaryNoise N K) < 1 / (51200 * primitiveCap) := by
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hJ : (0 : ℝ) < primitiveCap := by exact_mod_cast cap_positive
  have hx := ordinary_scalar_tail hn hK (min_le_left
    (activityNoiseRoom N) (relationNoiseRoom N K))
  have hw := ordinary_scalar_tail hn hK (min_le_right
    (activityNoiseRoom N) (relationNoiseRoom N K))
  have he : (2 * (N : ℝ)) * (1 / (2 * blockScale N)) +
      (2 * (N : ℝ) ^ 2) * (1 / (2 * blockScale N)) = 1 / (51200 * primitiveCap) := by
    unfold blockScale
    field_simp
  unfold ordinarySumPrice
  rw [← he]
  exact add_lt_add (mul_lt_mul_of_pos_left hx (by positivity))
    (mul_lt_mul_of_pos_left hw (by positivity))

theorem ordinary_stopped_bill (P : ComputationalParameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N)) (hmind : E.mind = P.mind)
    (K : ℝ) :
    (∑ d ∈ Finset.univ.filter
      (fun d : OrdinaryRows N ↦ (ordinaryConstant P E hmind).matrix (ordinaryCoordinate d) ≠ 0),
      2 * Real.exp (-((ordinaryAllowance K d) ^ 2 /
        (2 * loadNormSq ((ordinaryConstant P E hmind).matrix (ordinaryCoordinate d)) * 1)))) =
      ordinarySumPrice N K P.σ := by
  have hn (d : OrdinaryRows N) :
      (ordinaryConstant P E hmind).matrix (ordinaryCoordinate d) ≠ 0 := by
    intro h
    have hh := congrFun h (ordinaryCoordinate d)
    cases d <;>
      simp [ordinaryConstant, ordinaryCoordinate, PageFamily.matrix, P.σ_pos.ne'] at hh
  have hs (d : OrdinaryRows N) :
      loadNormSq ((ordinaryConstant P E hmind).matrix (ordinaryCoordinate d)) = P.σ ^ 2 := by
    cases d <;> simp [ordinaryConstant, ordinaryCoordinate, PageFamily.matrix, loadNormSq]
  rw [Finset.filter_eq_self.mpr (fun d _ ↦ hn d)]
  simp only [hs, mul_one]
  simp [OrdinaryRows, ordinaryAllowance, ordinarySumPrice, Fintype.sum_sum_type]
  ring

theorem ordinary_stopped_conditional (P : ComputationalParameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N)) (hmind : E.mind = P.mind)
    {K : ℝ} (hK : 0 < K) (hσ : P.σ = ordinaryNoise N K)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + 1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    E.ground.μ.real (A ∩ E.ownExcursion ordinaryCoordinate (ordinaryAllowance K) τ 1) /
      E.ground.μ.real A < 1 / (51200 * primitiveCap) := by
  have h := E.ownExcursion_conditional (ordinaryConstant P E hmind) ordinaryCoordinate
    (ordinaryAllowance K) (ordinary_allowance_positive P hK) hτ 1 (by norm_num) hH hA
  simp only [NNReal.coe_one] at h
  rw [ordinary_stopped_bill, hσ] at h
  exact h.trans_lt (ordinary_sum_price P.size hK)

theorem ordinary_stopped_probability (P : ComputationalParameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N)) (hmind : E.mind = P.mind)
    {K : ℝ} (hK : 0 < K) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + 1 ≤ E.horizon) :
    E.ground.μ.real (E.ownExcursion ordinaryCoordinate (ordinaryAllowance K) τ 1) ≤
      ordinarySumPrice N K P.σ := by
  have h := E.ownExcursion_probability (ordinaryConstant P E hmind) ordinaryCoordinate
    (ordinaryAllowance K) (ordinary_allowance_positive P hK) hτ 1 (by norm_num) hH
  simpa only [NNReal.coe_one, ordinary_stopped_bill] using h

/-- One complete finite operation event, using actual native stopping cuts.
Its union price does not require independence between operations or trials. -/
theorem finite_native_noise (n : ℕ)
    (E : StateExperiment Ω (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (hmind : E.mind = (fixedParameters n).mind)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (count : ℝ) / (51200 * primitiveCap) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ k < count, ω ∉ E.ownExcursion ordinaryCoordinate
          (ordinaryAllowance (preparedRowRadius n)) (actCut E k count) 1 := by
  have := E.ground.probability
  let price := ordinarySumPrice (n + 4) (preparedRowRadius n) (fixedParameters n).σ
  have hb (k : Fin count) :
      E.ground.μ.real (E.ownExcursion ordinaryCoordinate (ordinaryAllowance (preparedRowRadius n))
        (actCut E k count) 1) ≤ price :=
    ordinary_stopped_probability (fixedParameters n) E hmind (prepared_radius_positive n)
      (actCut_stopping E k count) (Filter.Eventually.of_forall fun ω ↦
        (add_le_add (actCut_le E k count ω) le_rfl).trans hH)
  obtain ⟨good, hm, _, hg, hp⟩ := finite_certificate_event E.ground.μ
    univ MeasurableSet.univ (ε := 0) (by simp)
    (fun k : Fin count ↦ E.ownExcursion ordinaryCoordinate (ordinaryAllowance (preparedRowRadius n))
      (actCut E k count) 1) (fun _ ↦ price) hb
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good, hm, ?_, fun ω hω ↦ ⟨(hg ω hω).1,
    fun k hk ↦ (hg ω hω).2 ⟨k, hk⟩⟩⟩
  have hσ : (fixedParameters n).σ = ordinaryNoise (↑(n + 4)) (preparedRowRadius n) := by
    simp only [fixedParameters, Nat.cast_add, Nat.cast_ofNat]
  have hprice : price ≤ 1 / (51200 * primitiveCap) := by
    dsimp only [price]
    rw [hσ]
    exact (ordinary_sum_price (by omega : 4 ≤ n + 4) (prepared_radius_positive n)).le
  have hsum : (count : ℝ) * price ≤ (count : ℝ) / (51200 * primitiveCap) := by
    simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left hprice (Nat.cast_nonneg count)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add] at hp
  linarith [min_le_right (1 : ℝ) ((count : ℝ) * price)]

/-- Conditional failure at the actual native cut, including a harmless
deadline alternative off a successful prefix. No conditional chance is assumed. -/
theorem ordinary_native_conditional (P : ComputationalParameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N)) (hmind : E.mind = P.mind)
    {K : ℝ} (hK : 0 < K) (hσ : P.σ = ordinaryNoise N K)
    (k : ℕ) (D : ℝ≥0) (hD : D + 1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[(actCut_stopping E k D).measurableSpace] A) :
    E.ground.μ.real (A ∩ E.ownExcursion ordinaryCoordinate (ordinaryAllowance K)
      (actCut E k D) 1) / E.ground.μ.real A < 1 / (51200 * primitiveCap) :=
  ordinary_stopped_conditional P E hmind hK hσ (actCut_stopping E k D)
    (Filter.Eventually.of_forall fun ω ↦ (add_le_add (actCut_le E k D ω) le_rfl).trans hD) hA

theorem quiet_of_no_excursion (n : ℕ)
    (E : StateExperiment Ω (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (τ : Ω → ℝ≥0) (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω)
    (hgood : ω ∉ E.ownExcursion ordinaryCoordinate
      (ordinaryAllowance (preparedRowRadius n)) τ 1) :
    Quiet n (E.supportHistory ω) (τ ω) := by
  have h (r : ℝ) := E.driver_of_no_excursion ordinaryCoordinate
    (ordinaryAllowance (preparedRowRadius n)) (r := r) hg hgood
  constructor
  · intro i s hs
    have hh := h ((τ ω : ℝ) + s) ⟨by linarith [hs.1], by
      change (τ ω : ℝ) + s ≤ (τ ω : ℝ) + 1
      linarith [hs.2]⟩ (.inl i)
    simpa only [ordinaryCoordinate, ordinaryAllowance, Nat.cast_add, Nat.cast_ofNat,
      Real.toNNReal_coe] using hh
  · intro s hs i j
    have hh := h ((τ ω : ℝ) + s) ⟨by linarith [hs.1], by
      change (τ ω : ℝ) + s ≤ (τ ω : ℝ) + 1
      linarith [hs.2]⟩ (.inr (i, j))
    simpa only [ordinaryCoordinate, ordinaryAllowance, Nat.cast_add, Nat.cast_ofNat,
      Real.toNNReal_coe] using hh

end
end MindFormal.A595Paper

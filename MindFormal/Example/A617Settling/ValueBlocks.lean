import MindFormal.Example.A617Settling.Values
import MindFormal.Example.A617Settling.Dose
import MindFormal.Tools.A617Settling.BlockVariation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Block integration by parts for each complete transformed III writer.
The forcing retains the actual returned input and the original trace. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal

def valueForcing (R : PhysicalGlobalData 1 2 Unit Unit) (b : Fin 2) (t : ℝ) : ℝ :=
  valueEta b * presence (R.state t) * valueFactor (valueEta b) R t * R.input t 0

theorem transformedValue_continuous (R : PhysicalGlobalData 1 2 Unit Unit) (b : Fin 2) :
    Continuous (transformedValue R b) :=
  (valueFactor_continuous _ _).mul ((value_continuous b).comp R.realPath.continuous)

theorem transformedNoise_continuous (R : PhysicalGlobalData 1 2 Unit Unit) (b : Fin 2) :
    Continuous (transformedNoise R b) := by
  have hN : Continuous (fun t : ℝ ↦ R.driver t.toNNReal (.inr (.inr (.inl (0, b, ()))))) :=
    by fun_prop
  have hi := intervalIntegral.continuous_primitive (μ := volume) (fun a c ↦
    ((valueFactorRate_continuous (valueEta b) R).mul hN).intervalIntegrable a c) 0
  exact ((valueFactor_continuous _ _).mul hN).sub hi

theorem valueForcing_integrable (ε : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit)
    (hR : R.data = coefficients ε) (b : Fin 2) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    IntervalIntegrable (valueForcing R b) volume a c := by
  have hβ := physicalGlobal_drift_coordinate_integrable R
    (.inr (.inr (.inl (0, b, ())))) ha hac
  rw [hR] at hβ
  have hfirst := hβ.continuousOn_mul (valueFactor_continuous (valueEta b) R).continuousOn
  have hsecond : IntervalIntegrable (fun t ↦ valueFactorRate (valueEta b) R t *
      value (R.state t) b) volume a c := ((valueFactorRate_continuous (valueEta b) R).mul
    ((value_continuous b).comp R.realPath.continuous)).intervalIntegrable a c
  have hthird : IntervalIntegrable (fun t ↦ valueDamping (valueEta b) (R.state t) *
      transformedValue R b t) volume a c :=
    (((valueDamping_continuous (valueEta b)).comp R.realPath.continuous).mul
    (transformedValue_continuous R b)).intervalIntegrable a c
  apply (hfirst.add hsecond |>.add hthird).congr
  intro t _
  have he := value_transformed_writer ε (R.input t) (R.pulse t) (R.realPath t) b
  change valueFactor (valueEta b) R t *
      assembledDrift (coefficients ε) (R.input t) (R.pulse t) (R.state t)
        (.inr (.inr (.inl (0, b, ())))) +
      valueFactorRate (valueEta b) R t * value (R.state t) b =
      valueForcing R b t - valueDamping (valueEta b) (R.state t) *
        transformedValue R b t at he
  linarith only [he]

theorem transformed_value_increment (ε : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit)
    (hR : R.data = coefficients ε) (b : Fin 2) (s t : ℝ≥0) (hst : s ≤ t) :
    transformedValue R b t - transformedValue R b s =
      (∫ u in (s : ℝ)..(t : ℝ), valueForcing R b u -
        valueDamping (valueEta b) (R.state u) * transformedValue R b u) +
      (transformedNoise R b t - transformedNoise R b s) := by
  have hi {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
      IntervalIntegrable (fun u ↦ valueForcing R b u -
        valueDamping (valueEta b) (R.state u) * transformedValue R b u) volume a c :=
    (valueForcing_integrable ε R hR b ha hac).sub
      ((((valueDamping_continuous _).comp R.realPath.continuous).mul
        (transformedValue_continuous R b)).intervalIntegrable a c)
  have he0 := transformed_value_equation ε R hR b s
  have he1 := transformed_value_equation ε R hR b t
  let f : ℝ → ℝ := fun u ↦ valueForcing R b u -
    valueDamping (valueEta b) (R.state u) * transformedValue R b u
  have hadd : (∫ u in (0 : ℝ)..(s : ℝ), f u) +
      (∫ u in (s : ℝ)..(t : ℝ), f u) = ∫ u in (0 : ℝ)..(t : ℝ), f u :=
    intervalIntegral.integral_add_adjacent_intervals
    (hi (a := 0) le_rfl s.coe_nonneg) (hi s.coe_nonneg hst)
  change transformedValue R b s - transformedValue R b 0 =
    (∫ u in (0 : ℝ)..(s : ℝ), f u) +
    transformedNoise R b s at he0
  change transformedValue R b t - transformedValue R b 0 =
    (∫ u in (0 : ℝ)..(t : ℝ), f u) +
    transformedNoise R b t at he1
  change transformedValue R b t - transformedValue R b s =
    (∫ u in (s : ℝ)..(t : ℝ), f u) + (transformedNoise R b t - transformedNoise R b s)
  linarith only [he0, he1, hadd]

theorem valueForcing_bounds (R : PhysicalGlobalData 1 2 Unit Unit) (b : Fin 2)
    (t : ℝ) (hu : R.input t 0 ∈ Icc (0 : ℝ) 3) :
    valueForcing R b t ∈ Icc (0 : ℝ) (3 * valueEta b) := by
  have hη := (valueEta_pos b).le
  have hC := presence_bounds (R.realPath t)
  have hφ := valueFactor_bounds (valueEta b) hη R t
  have hφ0 := multiplier_pos (valueEta b) (presence (R.state t))
  have hk0 : 0 ≤ valueEta b * presence (R.state t) * valueFactor (valueEta b) R t :=
    mul_nonneg (mul_nonneg hη hC.1) hφ0.le
  have hk : valueEta b * presence (R.state t) * valueFactor (valueEta b) R t ≤ valueEta b := by
    calc
      _ ≤ (valueEta b * 1) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hC.2.le hη) hφ.2 hφ0.le
          (mul_nonneg hη zero_le_one)
      _ = _ := by ring
  exact ⟨mul_nonneg hk0 hu.1, (mul_le_mul hk hu.2 hu.1 hη).trans_eq (by ring)⟩

theorem value_block_bound (ε : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit)
    (hR : R.data = coefficients ε) (b : Fin 2) (s : ℝ) (hs : 0 ≤ s) (T : ℝ≥0)
    (hu : ∀ t, R.input t 0 ∈ Icc (0 : ℝ) 3) {K : ℝ} (hK : 0 ≤ K)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) T,
      |transformedNoise R b (s + t) - transformedNoise R b s| ≤ K) :
    |transformedValue R b (s + T)| ≤
      |transformedValue R b s| /
        forwardFactor (fun t ↦ valueDamping (valueEta b) (R.state (s + t))) T +
      3 * valueEta b * T + 2 * K := by
  let d := fun t ↦ valueDamping (valueEta b) (R.state (s + t))
  let f := fun t ↦ valueForcing R b (s + t)
  let Z := fun t ↦ transformedValue R b (s + t)
  let N := fun t ↦ transformedNoise R b (s + t)
  have hd : IntervalIntegrable d volume 0 T :=
    (((valueDamping_continuous _).comp R.realPath.continuous).comp
      (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hf : IntervalIntegrable f volume 0 T := by
    simpa only [sub_self, add_sub_cancel_left] using
      (valueForcing_integrable ε R hR b hs (le_add_of_nonneg_right T.coe_nonneg)).comp_add_left s
  have heq : ∀ t ∈ Icc (0 : ℝ) T,
      Z t = Z 0 + (∫ u in (0 : ℝ)..t, f u - d u * Z u) + (N t - N 0) := by
    intro t ht
    have he := transformed_value_increment ε R hR b s.toNNReal (s + t).toNNReal
      (Real.toNNReal_mono (le_add_of_nonneg_right ht.1))
    rw [Real.coe_toNNReal s hs, Real.coe_toNNReal (s + t) (add_nonneg hs ht.1)] at he
    have hi := intervalIntegral.integral_comp_add_left (fun u ↦ valueForcing R b u -
      valueDamping (valueEta b) (R.state u) * transformedValue R b u) s (a := 0) (b := t)
    simp only [add_zero] at hi
    dsimp only [Z, N, f, d]
    simp only [add_zero]
    rw [hi]
    linarith only [he]
  have hh := block_bound T d f Z N hd hf
    ((transformedValue_continuous R b).comp (continuous_const.add continuous_id))
    ((transformedNoise_continuous R b).comp (continuous_const.add continuous_id)) heq
    (b0 := 3 * valueEta b) (b1 := 0)
    (mul_nonneg (by norm_num) (valueEta_pos b).le) hK
    (fun t _ ↦ (valueDamping_bounds (valueEta_pos b).le (R.realPath (s + t))).1)
    (fun t _ ↦ by
      have hb := valueForcing_bounds R b (s + t) (hu _)
      simpa only [f, zero_mul, add_zero, abs_of_nonneg hb.1] using hb.2)
    (fun t ht ↦ by simpa only [N, add_zero] using hnoise t ht)
  simpa only [Z, d, add_zero, zero_mul] using hh

end
end MindFormal.A617Settling

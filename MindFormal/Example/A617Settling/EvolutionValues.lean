import MindFormal.Example.A617Settling.Values
import MindFormal.Run.A617Settling.EvolutionBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Estimates of the installed physical equations, including residual starts. -/
namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

def valueFactor (η : ℝ) (R : Evolution 1 2 Unit Unit) (t : ℝ) :=
  multiplier η (presence (R.state t))

def valueFactorRate (η : ℝ) (R : Evolution 1 2 Unit Unit) (t : ℝ) :=
  -η * presence (R.state t) * valueFactor η R t * presenceRate (R.state t)

theorem presence_derivative (ε : ℝ) (R : Evolution 1 2 Unit Unit)
    (hR : R.data = coefficients ε) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ presence (R.state s)) (presenceRate (R.state t)) (Ici 0) t := by
  have hd := R.trace_derivative t ht 0 ()
  rw [hR] at hd
  have hr1 : (coefficients ε).rate () = 1 := rfl
  rw [hr1, one_mul] at hd
  change HasDerivWithinAt (fun s ↦ trace (R.state s))
    (activity (R.state t) - trace (R.state t)) (Ici 0) t at hd
  have hr : 0 ≤ trace (R.state t) := (R.realPath t).property.2 0 ()
  have hc := hd.div (hd.const_add 1) (show 1 + trace (R.state t) ≠ 0 by positivity)
  have he : ((activity (R.state t) - trace (R.state t)) * (1 + trace (R.state t)) -
      trace (R.state t) * (activity (R.state t) - trace (R.state t))) /
        (1 + trace (R.state t)) ^ 2 = presenceRate (R.state t) := by
    unfold presenceRate
    congr 1
    ring
  rw [he] at hc
  exact hc

theorem valueFactor_continuous (η : ℝ) (R : Evolution 1 2 Unit Unit) :
    Continuous (valueFactor η R) := by
  have hc := presence_continuous.comp R.realPath.continuous
  change Continuous (fun t ↦ Real.exp (-η * presence (R.state t) ^ 2 / 2))
  exact Real.continuous_exp.comp (((hc.pow 2).const_mul (-η)).div_const 2)

theorem valueFactorRate_continuous (η : ℝ) (R : Evolution 1 2 Unit Unit) :
    Continuous (valueFactorRate η R) := by
  exact ((continuous_const.mul (presence_continuous.comp R.realPath.continuous)).mul
    (valueFactor_continuous η R)).mul (presenceRate_continuous.comp R.realPath.continuous)

theorem valueFactor_derivative (ε η : ℝ) (R : Evolution 1 2 Unit Unit)
    (hR : R.data = coefficients ε) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (valueFactor η R) (valueFactorRate η R t) (Ici 0) t := by
  exact (multiplier_hasDerivAt η (presence (R.state t))).comp_hasDerivWithinAt t
    (presence_derivative ε R hR ht)

theorem valueFactor_ac (ε η : ℝ) (R : Evolution 1 2 Unit Unit)
    (hR : R.data = coefficients ε) (T : ℝ≥0) :
    AbsolutelyContinuousOnInterval (valueFactor η R) 0 T :=
  ac_of_continuous_within_derivative T _ _ (valueFactorRate_continuous η R).continuousOn
    (fun _ ht ↦ valueFactor_derivative ε η R hR ht.1)

theorem valueFactor_bounds (η : ℝ) (hη : 0 ≤ η)
    (R : Evolution 1 2 Unit Unit) (t : ℝ) :
    Real.exp (-η / 2) ≤ valueFactor η R t ∧ valueFactor η R t ≤ 1 :=
  multiplier_bounds hη ⟨(presence_bounds (R.realPath t)).1,
    (presence_bounds (R.realPath t)).2.le⟩

def valueEta (b : Fin 2) : ℝ := (![1, 2] : Fin 2 → ℝ) b

theorem valueEta_pos (b : Fin 2) : 0 < valueEta b := by
  fin_cases b <;> norm_num [valueEta]

def transformedValue (R : Evolution 1 2 Unit Unit) (b : Fin 2) (t : ℝ) :=
  valueFactor (valueEta b) R t * value (R.state t) b

def transformedNoise (R : Evolution 1 2 Unit Unit) (b : Fin 2) (t : ℝ) :=
  valueFactor (valueEta b) R t * R.driver t.toNNReal (.inr (.inr (.inl (0, b, ())))) -
    ∫ s in (0 : ℝ)..t,
      valueFactorRate (valueEta b) R s * R.driver s.toNNReal (.inr (.inr (.inl (0, b, ()))))

theorem transformed_value_control (R : Evolution 1 2 Unit Unit)
    (b : Fin 2) (t : ℝ) :
    |value (R.state t) b| ≤ Real.exp (valueEta b / 2) * |transformedValue R b t| := by
  exact transformed_control (valueEta_pos b).le
    ⟨(presence_bounds (R.realPath t)).1, (presence_bounds (R.realPath t)).2.le⟩ le_rfl

theorem transformed_value_equation (ε : ℝ) (R : Evolution 1 2 Unit Unit)
    (hR : R.data = coefficients ε) (b : Fin 2) (t : ℝ≥0) :
    transformedValue R b t - transformedValue R b 0 =
      (∫ s in (0 : ℝ)..(t : ℝ),
        valueEta b * presence (R.state s) * valueFactor (valueEta b) R s * R.input s 0 -
        valueEta b * presence (R.state s) ^ 2 * transformedValue R b s) +
      transformedNoise R b t := by
  let η := valueEta b
  let β := fun s ↦ assembledDrift (coefficients ε) (R.input s) (R.pulse s)
    (R.state s) (.inr (.inr (.inl (0, b, ()))))
  let Z := fun s ↦ value (R.state s) b
  let N := fun s : ℝ ↦ R.driver s.toNNReal (.inr (.inr (.inl (0, b, ()))))
  have hi : IntervalIntegrable β volume 0 t := by
    have h := R.drift_coordinate_integrable
      (.inr (.inr (.inl (0, b, ())))) le_rfl t.coe_nonneg
    rwa [hR] at h
  have hZ : Continuous Z := value_continuous b |>.comp R.realPath.continuous
  have hN : Continuous N := by unfold N; fun_prop
  have heq : ∀ s ∈ Icc (0 : ℝ) t, Z s = Z 0 + (∫ u in (0 : ℝ)..s, β u) + (N s - N 0) := by
    intro s hs
    have h := R.increment (.inr (.inr (.inl (0, b, ())))) rfl le_rfl hs.1
    rw [hR] at h
    change Z s - Z 0 = (∫ u in (0 : ℝ)..s, β u) + (N s - N 0) at h
    linarith only [h]
  have hd : ∀ᵐ s, s ∈ uIcc (0 : ℝ) t →
      HasDerivAt (valueFactor η R) (valueFactorRate η R s) s := by
    have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with s hs hst
    have hs0 := (uIcc_of_le t.coe_nonneg ▸ hst).1
    exact (valueFactor_derivative ε η R hR hs0).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_ne hs0 (Ne.symm hs)))
  have hp := product_equation t (valueFactor η R) (valueFactorRate η R) β Z N
    (valueFactor_ac ε η R hR t) ((valueFactorRate_continuous η R).intervalIntegrable _ _)
    hd hi hZ hN heq
  have hfield : (∫ s in (0 : ℝ)..(t : ℝ), valueFactor η R s * β s + valueFactorRate η R s * Z s) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        valueEta b * presence (R.state s) * valueFactor (valueEta b) R s * R.input s 0 -
        valueEta b * presence (R.state s) ^ 2 * transformedValue R b s := by
    apply intervalIntegral.integral_congr
    intro s _
    exact value_transformed_writer ε (R.input s) (R.pulse s) (R.realPath s) b
  rw [hfield] at hp
  have hN0 : N 0 = 0 := by simp [N, R.driver_zero]
  rw [hN0] at hp
  simp only [sub_zero] at hp
  change valueFactor η R t * Z t - valueFactor η R 0 * Z 0 = _
  unfold transformedNoise
  simpa only [η, N, add_sub_assoc] using hp

end
end MindFormal.A617Settling.Evolution

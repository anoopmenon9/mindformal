import MindFormal.Tools.A617Settling.PhaseStationary
import MindFormal.Tools.A617Settling.IntegralAverage
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Continuous-time occupation averages of a measurable semiflow. -/
namespace MindFormal.A617Settling.FlowAverage
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {S : Type*} [MeasurableSpace S]
variable {F : ℝ≥0 → S → S}

def occupation (F : ℝ≥0 → S → S) (f : S → ℝ) (x : S) : ℝ :=
  ∫ t in 0..1, f (F t.toNNReal x)

def timeAverage (F : ℝ≥0 → S → S) (f : S → ℝ) (T : ℝ) (x : S) : ℝ :=
  T⁻¹ * ∫ t in 0..T, f (F t.toNNReal x)

theorem occupation_measurable
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    {f : S → ℝ} (hf : Measurable f) : Measurable (occupation F f) := by
  have hh := (hf.comp (phase_map_measurable hm)).stronglyMeasurable.integral_prod_left'
    (μ := (volume.restrict (Ioc (0 : ℝ) 1)))
  unfold occupation
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    Function.comp_apply] using hh.measurable

omit [MeasurableSpace S] in
theorem occupation_bound {f : S → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : S) :
    |occupation F f x| ≤ C := by
  simpa only [occupation, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun t _ ↦ show ‖f (F t.toNNReal x)‖ ≤ C from by
        simpa only [Real.norm_eq_abs] using hb (F t.toNNReal x)))

theorem read_intervalIntegrable
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (x : S) (a b : ℝ) : IntervalIntegrable (fun t ↦ f (F t.toNNReal x)) volume a b := by
  exact bounded_intervalIntegrable
    (hf.comp ((phase_map_measurable hm).comp measurable_prodMk_right))
    (fun t ↦ hb (F t.toNNReal x)) a b

omit [MeasurableSpace S] in
theorem occupation_iterate
    (ha : ∀ s t x, F t (F s x) = F (s + t) x)
    (f : S → ℝ) (k : ℕ) (x : S) :
    occupation F f ((F 1)^[k] x) = ∫ t in (k : ℝ)..(k : ℝ)+1, f (F t.toNNReal x) := by
  have hi (n : ℕ) (t : ℝ≥0) : F t ((F 1)^[n] x) = F (n+t) x := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ha, ih]
      congr 1
      push_cast
      ring
  unfold occupation
  simp_rw [hi]
  calc
    _ = ∫ t in 0..1, f (F (t+(k : ℝ)).toNNReal x) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht
      change f (F (k+t.toNNReal) x) = f (F (t+(k : ℝ)).toNNReal x)
      congr 2
      apply Subtype.ext
      change (k : ℝ)+(t.toNNReal : ℝ) = ((t+(k : ℝ)).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ ht.1,
        Real.coe_toNNReal _ (add_nonneg ht.1 (Nat.cast_nonneg k))]
      ring
    _ = _ := by
      simpa only [zero_add, add_comm (1 : ℝ)] using
        (intervalIntegral.integral_comp_add_right (fun t ↦ f (F t.toNNReal x))
          (k : ℝ) (a := 0) (b := 1))

theorem average_occupation
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    (ha : ∀ s t x, F t (F s x) = F (s+t) x)
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (n : ℕ) (x : S) :
    birkhoffAverage ℝ (F 1) (occupation F f) n x = timeAverage F f n x := by
  unfold birkhoffAverage birkhoffSum timeAverage
  simp only [smul_eq_mul, occupation_iterate ha]
  congr 1
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
    (intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
      (n := n) (fun k _ ↦ by
        simpa only [Nat.cast_add, Nat.cast_one] using
          read_intervalIntegrable hm hf hb x k (k+1)))

theorem occupation_integral {ρ : Measure S} [IsProbabilityMeasure ρ]
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ x, occupation F f x ∂ρ) = ∫ x, f x ∂phaseLaw F ρ := by
  rw [phaseLaw_integral hm hf hb]
  simp only [occupation, intervalIntegral.integral_of_le zero_le_one]
  have hmf : Measurable (fun p : ℝ × S ↦ f (F p.1.toNNReal p.2)) :=
    hf.comp (phase_map_measurable hm)
  have hi : Integrable (Function.uncurry (fun t x ↦ f (F t.toNNReal x)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod ρ) :=
    Integrable.of_bound hmf.aestronglyMeasurable C
      (.of_forall fun p ↦ by
        change ‖f (F p.1.toNNReal p.2)‖ ≤ C
        simpa only [Real.norm_eq_abs] using hb (F p.1.toNNReal p.2))
  exact (integral_integral_swap hi).symm

omit [MeasurableSpace S] in
theorem timeAverage_shift (ha : ∀ s t x, F t (F s x) = F (s + t) x)
    (f : S → ℝ) (c : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (x : S) :
    timeAverage F f T (F c x) =
      integralAverage (fun t ↦ f (F (t+(c : ℝ)).toNNReal x)) T := by
  unfold timeAverage integralAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  change f (F t.toNNReal (F c x)) = f (F (t+(c : ℝ)).toNNReal x)
  rw [ha]
  congr 2
  apply Subtype.ext
  change (c : ℝ)+(t.toNNReal : ℝ) = ((t+(c : ℝ)).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ ht.1,
    Real.coe_toNNReal _ (add_nonneg ht.1 c.coe_nonneg)]
  ring

end
end MindFormal.A617Settling.FlowAverage

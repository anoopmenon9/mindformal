import MindFormal.Tools.ReflectedODE
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.MetricSpace.Contracting
set_option linter.style.header false

/-!
02.12, fixed-mode measurable-time extension for ordinary coordinate floors.
The theorems construct a pathwise solution for jointly measurable drifts
uniformly Lipschitz in state on the selected finite horizon, with bounded drift
at zero. They do not construct the complete mind's staged growth estimates or
the coupled mode/history recursion. Those are explicitly remaining B0 work.
Stochastic application is restricted to constant additive amplitudes.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Nat NNReal

/-- 02.12: continuous primitive on [0,H] of an interval-integrable finite
vector function. Pointwise continuity of the integrand is not required. -/
def horizonPrimitive {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H)
    (f : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H) :
    C(HorizonTime H, I → ℝ) :=
  ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s, by
    have hc : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (Icc 0 H) := by
      simpa only [uIcc_of_le hH] using
        intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
    exact hc.domRestrict⟩

/-- 02.12. On H>=0 and a finite real coordinate space, a jointly measurable
drift uniformly L-Lipschitz in state on [0,H], whose value at zero has norm
bounded by a real M there, is interval integrable along every supplied
continuous path. The state path is extended constantly outside the interval;
only values inside it enter the integral. No continuity in time is assumed. -/
theorem timeDrift_intervalIntegrable {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (b : ℝ → (I → ℝ) → (I → ℝ))
    (hm : Measurable (Function.uncurry b)) {L : ℝ≥0}
    (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t)) (M : ℝ)
    (hM : ∀ t ∈ Icc 0 H, ‖b t 0‖ ≤ M) (x : C(HorizonTime H, I → ℝ)) :
    IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr
  have hmeas : Measurable (fun t ↦ b t (x.IccExtend hH t)) :=
    hm.comp (measurable_id.prodMk (x.IccExtend hH).continuous.measurable)
  apply Integrable.of_bound hmeas.aestronglyMeasurable.restrict ((L : ℝ) * ‖x‖ + M)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  let t' : HorizonTime H := ⟨t, ht⟩
  have he : x.IccExtend hH t = x t' := Set.IccExtend_val hH x t'
  have hb := (hL t ht).dist_le_mul (x t') 0
  rw [dist_eq_norm, dist_zero_right] at hb
  rw [he]
  calc
    ‖b t (x t')‖ ≤ ‖b t (x t') - b t 0‖ + ‖b t 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (L : ℝ) * ‖x t'‖ + M := add_le_add hb (hM t ht)
    _ ≤ (L : ℝ) * ‖x‖ + M := by gcongr; exact x.norm_coe_le_norm t'

/-- 02.12: the free input of a reflected measurable-time integral equation.
The supplied integrability certificate is obtained from primitive measurable,
Lipschitz and bounded-zero-drift hypotheses by timeDrift_intervalIntegrable. -/
def timeReflectedInput {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H)
    (b : ℝ → (I → ℝ) → (I → ℝ))
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    (start : I → ℝ) (w x : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  ContinuousMap.const _ start + horizonPrimitive hH _ (hi x) + w

/-- 02.12: one measurable-time reflected Picard step; additive driver only. -/
def timeReflectedPicard {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H)
    (reflect : I → Bool) (b : ℝ → (I → ℝ) → (I → ℝ))
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    (start : I → ℝ) (w x : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  productReflection reflect (timeReflectedInput hH b hi start w x)

/-- 02.12. For H>=0, finite coordinates, any floor mask, start and
continuous additive driver, suppose b is interval integrable along every
continuous candidate and uniformly L-Lipschitz in state on [0,H]. If the
distance of two candidates through t is bounded by a continuous scalar D,
nonnegative on [0,t], their next reflected Picard iterates differ at t by at
most 2 L times the integral of D. No continuity of b in time is assumed. -/
theorem timeReflectedPicard_integral_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : ℝ → (I → ℝ) → (I → ℝ))
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t)) (start : I → ℝ)
    (w x y : C(HorizonTime H, I → ℝ)) (t : HorizonTime H)
    (D : ℝ → ℝ) (hDc : Continuous D)
    (hDn : ∀ s ∈ Icc 0 (t : ℝ), 0 ≤ D s)
    (hD : ∀ s, s ≤ t → ‖x s - y s‖ ≤ D s) :
    ‖timeReflectedPicard hH reflect b hi start w x t -
      timeReflectedPicard hH reflect b hi start w y t‖ ≤
        2 * L * ∫ s in (0 : ℝ)..(t : ℝ), D s := by
  have hin : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), D s :=
    intervalIntegral.integral_nonneg t.property.1 hDn
  have hib (u : C(HorizonTime H, I → ℝ)) (r : HorizonTime H) :
      IntervalIntegrable (fun s ↦ b s (u.IccExtend hH s)) volume 0 r :=
    (hi u).mono_set (by
      rw [uIcc_of_le r.property.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl r.property.2)
  have bound := productReflection_error reflect
    (timeReflectedInput hH b hi start w x) (timeReflectedInput hH b hi start w y) t
    (mul_nonneg L.coe_nonneg hin) (by
      intro r hr
      change ‖(start + (∫ s in (0 : ℝ)..(r : ℝ), b s (x.IccExtend hH s)) + w r) -
        (start + (∫ s in (0 : ℝ)..(r : ℝ), b s (y.IccExtend hH s)) + w r)‖ ≤ _
      rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hib x r) (hib y r)]
      calc
        _ ≤ ∫ s in (0 : ℝ)..(r : ℝ), (L : ℝ) * D s := by
          apply (intervalIntegral.norm_integral_le_integral_norm r.property.1).trans
          apply intervalIntegral.integral_mono_on r.property.1
            ((hib x r).sub (hib y r)).norm
            ((continuous_const.mul hDc).intervalIntegrable _ _)
          intro s hs
          let s' : HorizonTime H := ⟨s, hs.1, hs.2.trans r.property.2⟩
          have hx : x.IccExtend hH s = x s' := Set.IccExtend_val hH x s'
          have hy : y.IccExtend hH s = y s' := Set.IccExtend_val hH y s'
          change ‖b s (x.IccExtend hH s) - b s (y.IccExtend hH s)‖ ≤ (L : ℝ) * D s
          rw [hx, hy, ← dist_eq_norm]
          exact ((hL s s'.property).dist_le_mul _ _).trans
            (mul_le_mul_of_nonneg_left (hD s' (hs.2.trans hr)) L.coe_nonneg)
        _ = (L : ℝ) * ∫ s in (0 : ℝ)..(r : ℝ), D s :=
          intervalIntegral.integral_const_mul _ _
        _ ≤ (L : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), D s := by
          gcongr
          apply intervalIntegral.integral_mono_interval le_rfl r.property.1 hr
            ?_ (hDc.intervalIntegrable _ _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hDn s ⟨hs.1.le, hs.2⟩)
  simpa only [timeReflectedPicard, mul_assoc] using bound

/-- 02.12. For H>=0, finite coordinates, an arbitrary floor mask, start
and continuous additive driver, an interval-integrable-along-paths drift
uniformly L-Lipschitz in state on [0,H] has n-th reflected Picard iterate
distance at t bounded by (2 L t)^n/n! times the starting uniform distance.
Pathwise integrability suffices; no time continuity or contraction is assumed. -/
theorem timeReflectedPicard_iterate_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : ℝ → (I → ℝ) → (I → ℝ))
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t)) (start : I → ℝ)
    (w x y : C(HorizonTime H, I → ℝ)) (n : ℕ) (t : HorizonTime H) :
    ‖((timeReflectedPicard hH reflect b hi start w)^[n] x) t -
      ((timeReflectedPicard hH reflect b hi start w)^[n] y) t‖ ≤
      ((2 * (L : ℝ)) * (t : ℝ)) ^ n / n ! * dist x y := by
  induction n generalizing t with
  | zero =>
    simpa [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist (f := x) (g := y) t)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply (timeReflectedPicard_integral_bound hH reflect b hi hL start w _ _ t
      (fun s ↦ ((2 * (L : ℝ)) * s) ^ n / n ! * dist x y) (by fun_prop)
      (by intro s hs; have hs0 := hs.1; positivity) (fun s _ ↦ ih s)).trans_eq
    simp only [mul_pow]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnfac : (n ! : ℝ) ≠ 0 := by positivity
    field_simp

/-- 02.12. On H>=0, finite coordinates, any floor mask, start and
continuous additive driver, a jointly measurable drift uniformly L-Lipschitz
in state on [0,H] and bounded at zero there has a unique continuous reflected
integral-equation solution on the whole horizon. M is its stated real bound
at zero. Factorial iteration proves existence and uniqueness. This is a
fixed-mode theorem; it does not supply the complete mind's growth estimates,
causal-world or event gluing. The stochastic application has constant amplitudes. -/
theorem timeReflectedODE_global_lipschitz {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : ℝ → (I → ℝ) → (I → ℝ))
    (hm : Measurable (Function.uncurry b)) {L : ℝ≥0}
    (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t)) (M : ℝ)
    (hM : ∀ t ∈ Icc 0 H, ‖b t 0‖ ≤ M) (start : I → ℝ)
    (w : C(HorizonTime H, I → ℝ)) :
    let hi := timeDrift_intervalIntegrable hH b hm hL M hM
    ∃! x : C(HorizonTime H, I → ℝ), timeReflectedPicard hH reflect b hi start w x = x := by
  let hi := timeDrift_intervalIntegrable hH b hm hL M hM
  let F := timeReflectedPicard hH reflect b hi start w
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop
    ((2 * (L : ℝ)) * H)).eventually (gt_mem_nhds zero_lt_one) |>.exists
  let c : ℝ≥0 := ⟨((2 * (L : ℝ)) * H) ^ n / n !, by positivity⟩
  have hc : ContractingWith c F^[n] := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    rw [dist_eq_norm]
    apply (timeReflectedPicard_iterate_bound hH reflect b hi hL start w x y n t).trans
    change ((2 * (L : ℝ)) * (t : ℝ)) ^ n / n ! * dist x y ≤
      ((2 * (L : ℝ)) * H) ^ n / n ! * dist x y
    have ht0 := t.property.1
    gcongr
    exact t.property.2
  refine ⟨_, hc.isFixedPt_fixedPoint_iterate, ?_⟩
  intro y hy
  apply hc.fixedPoint_unique
  exact (show Function.IsFixedPt F y from hy).iterate n

/-- 02.12. For H>=0, a finite coordinate floor mask, any drift integrable
along continuous candidates, continuous additive driver with zero start, and
nonnegative reflected start coordinates, every fixed point of the measurable
time Picard map starts at the given start and stays nonnegative in each
reflected coordinate. No existence conclusion is assumed for other theorems;
this lemma identifies the initial/domain properties of a supplied fixed point. -/
theorem timeReflectedODE_initial_nonnegative {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : ℝ → (I → ℝ) → (I → ℝ))
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    (start : I → ℝ) (w x : C(HorizonTime H, I → ℝ))
    (hw : w ⟨0, le_rfl, hH⟩ = 0) (hs : ∀ i, reflect i = true → 0 ≤ start i)
    (hx : timeReflectedPicard hH reflect b hi start w x = x) :
    x ⟨0, le_rfl, hH⟩ = start ∧ ∀ t i, reflect i = true → 0 ≤ x t i := by
  have hstart : timeReflectedInput hH b hi start w x ⟨0, le_rfl, hH⟩ = start := by
    simp [timeReflectedInput, horizonPrimitive, hw]
  constructor
  · have he := productReflection_initial hH reflect (timeReflectedInput hH b hi start w x)
      (by simpa only [hstart] using hs)
    change timeReflectedPicard hH reflect b hi start w x _ = _ at he
    simpa only [hx, hstart] using he
  · intro t i hi'
    have he := (productReflection_coordinates reflect
      (timeReflectedInput hH b hi start w x) t i).1 hi'
    change 0 ≤ timeReflectedPicard hH reflect b hi start w x t i at he
    simpa only [hx] using he

end
end MindFormal

import MindFormal.Tools.Skorokhod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.MetricSpace.Contracting
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Nat NNReal

/-- 02.12: the free input of the reflected integral equation, from start,
ordinary integrated drift and a supplied continuous additive driving path w.
The extension outside [0,H] is constant at the endpoints and does not affect
any displayed time integral on that interval. -/
def reflectedInput {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H)
    (b : (I → ℝ) → (I → ℝ)) (hb : Continuous b) (start : I → ℝ)
    (w x : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  ⟨fun t ↦ start + (∫ s in (0 : ℝ)..(t : ℝ), b (x.IccExtend hH s)) + w t,
    continuous_const.add
      ((intervalIntegral.continuous_primitive
        (hb.comp (x.IccExtend hH).continuous).intervalIntegrable 0).comp
          continuous_subtype_val) |>.add w.continuous⟩

/-- 02.12: one reflected Picard iteration for a continuous additive input.
Application to a stochastic mind in this stage uses constant amplitudes;
state-dependent Itô integration is not defined by this operation. -/
def reflectedPicard {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H)
    (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ)) (hb : Continuous b)
    (start : I → ℝ) (w x : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  productReflection reflect (reflectedInput hH b hb start w x)

/-- 02.12. On H >= 0, let a finite-dimensional autonomous drift be globally
Lipschitz with constant L, and fix any start and continuous additive driver.
For two continuous candidate paths whose pointwise distance through t is bounded
by a continuous scalar function D nonnegative on [0,t], one reflected Picard iteration
has distance at t at most 2*L times the integral of D through t. The coordinate
floor mask is arbitrary; this is a derived estimate, not a fixed-point premise. -/
theorem reflectedPicard_integral_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    {L : ℝ≥0} (hb : LipschitzWith L b) (start : I → ℝ)
    (w x y : C(HorizonTime H, I → ℝ)) (t : HorizonTime H)
    (D : ℝ → ℝ) (hDc : Continuous D)
    (hDn : ∀ s ∈ Set.Icc 0 (t : ℝ), 0 ≤ D s)
    (hD : ∀ s, s ≤ t → ‖x s - y s‖ ≤ D s) :
    ‖reflectedPicard hH reflect b hb.continuous start w x t -
      reflectedPicard hH reflect b hb.continuous start w y t‖ ≤
        2 * L * ∫ s in (0 : ℝ)..(t : ℝ), D s := by
  have hi : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), D s :=
    intervalIntegral.integral_nonneg t.property.1 hDn
  have hbx : Continuous (fun s ↦ b (x.IccExtend hH s)) :=
    hb.continuous.comp (x.IccExtend hH).continuous
  have hby : Continuous (fun s ↦ b (y.IccExtend hH s)) :=
    hb.continuous.comp (y.IccExtend hH).continuous
  have bound := productReflection_error reflect
    (reflectedInput hH b hb.continuous start w x)
    (reflectedInput hH b hb.continuous start w y) t
    (mul_nonneg L.coe_nonneg hi) (by
      intro r hr
      change ‖(start + (∫ s in (0 : ℝ)..(r : ℝ), b (x.IccExtend hH s)) + w r) -
        (start + (∫ s in (0 : ℝ)..(r : ℝ), b (y.IccExtend hH s)) + w r)‖ ≤ _
      rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hbx.intervalIntegrable _ _)
          (hby.intervalIntegrable _ _)]
      calc
        _ ≤ ∫ s in (0 : ℝ)..(r : ℝ), (L : ℝ) * D s := by
          apply (intervalIntegral.norm_integral_le_integral_norm r.property.1).trans
          apply intervalIntegral.integral_mono_on r.property.1
            ((hbx.sub hby).norm.intervalIntegrable _ _)
            ((continuous_const.mul hDc).intervalIntegrable _ _)
          intro s hs
          let s' : HorizonTime H := ⟨s, hs.1, hs.2.trans r.property.2⟩
          have hs't : s' ≤ t := hs.2.trans hr
          have hx : x.IccExtend hH s = x s' := Set.IccExtend_val hH x s'
          have hy : y.IccExtend hH s = y s' := Set.IccExtend_val hH y s'
          change ‖b (x.IccExtend hH s) - b (y.IccExtend hH s)‖ ≤ (L : ℝ) * D s
          rw [hx, hy, ← dist_eq_norm]
          exact (hb.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hD s' hs't)
            L.coe_nonneg)
        _ = (L : ℝ) * ∫ s in (0 : ℝ)..(r : ℝ), D s :=
          intervalIntegral.integral_const_mul _ _
        _ ≤ (L : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), D s := by
          gcongr
          apply intervalIntegral.integral_mono_interval le_rfl r.property.1 hr
            ?_ (hDc.intervalIntegrable _ _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hDn s ⟨hs.1.le, hs.2⟩)
  simpa only [reflectedPicard, mul_assoc] using bound

/-- 02.12. For H >= 0, a finite vector drift globally Lipschitz with constant
L, any start, floor mask and continuous additive driver, the n-th reflected
Picard iterates of any two continuous paths differ at t by at most
(2*L*t)^n/n! times their initial uniform distance. This factorial estimate
supplies the contraction on every finite horizon, without a small-H premise. -/
theorem reflectedPicard_iterate_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    {L : ℝ≥0} (hb : LipschitzWith L b) (start : I → ℝ)
    (w x y : C(HorizonTime H, I → ℝ)) (n : ℕ) (t : HorizonTime H) :
    ‖((reflectedPicard hH reflect b hb.continuous start w)^[n] x) t -
      ((reflectedPicard hH reflect b hb.continuous start w)^[n] y) t‖ ≤
        ((2 * (L : ℝ)) * (t : ℝ)) ^ n / n ! * dist x y := by
  induction n generalizing t with
  | zero =>
    simpa [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist (f := x) (g := y) t)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply (reflectedPicard_integral_bound hH reflect b hb start w _ _ t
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

/-- 02.12. For H >= 0, a finite coordinate set, a globally Lipschitz drift,
any start, coordinate floor mask and continuous additive driver, some iterate
of the reflected Picard map is a strict contraction in the uniform norm.
The factorial bound, rather than an assumed contraction, supplies this fact. -/
theorem reflectedPicard_contracting_iterate {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    {L : ℝ≥0} (hb : LipschitzWith L b) (start : I → ℝ)
    (w : C(HorizonTime H, I → ℝ)) :
    ∃ (n : ℕ) (c : ℝ≥0), ContractingWith c
      (reflectedPicard hH reflect b hb.continuous start w)^[n] := by
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop
    ((2 * (L : ℝ)) * H)).eventually (gt_mem_nhds zero_lt_one) |>.exists
  let c : ℝ≥0 := ⟨((2 * (L : ℝ)) * H) ^ n / n !, by positivity⟩
  refine ⟨n, c, hn, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [dist_eq_norm]
  apply (reflectedPicard_iterate_bound hH reflect b hb start w x y n t).trans
  change ((2 * (L : ℝ)) * (t : ℝ)) ^ n / n ! * dist x y ≤
    ((2 * (L : ℝ)) * H) ^ n / n ! * dist x y
  have ht0 := t.property.1
  gcongr
  exact t.property.2

/-- 02.12. On every finite H >= 0, a finite-dimensional globally Lipschitz
autonomous drift, any start, any coordinate floor mask and any continuous
additive driver have a unique continuous reflected integral-equation solution.
This is existence, not a structure assuming a solution. To preserve the stated
start, the driver must additionally start at zero and reflected coordinates
must start nonnegative (proved separately). Stochastic applications here are
restricted to constant additive amplitudes; no Itô integral is constructed. -/
theorem reflectedODE_global_lipschitz {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    {L : ℝ≥0} (hb : LipschitzWith L b) (start : I → ℝ)
    (w : C(HorizonTime H, I → ℝ)) :
    ∃! x : C(HorizonTime H, I → ℝ),
      reflectedPicard hH reflect b hb.continuous start w x = x := by
  obtain ⟨n, c, hc⟩ := reflectedPicard_contracting_iterate hH reflect b hb start w
  let F := reflectedPicard hH reflect b hb.continuous start w
  have hfix := hc.isFixedPt_fixedPoint_iterate
  refine ⟨_, hfix, ?_⟩
  intro y hy
  apply hc.fixedPoint_unique
  exact (show Function.IsFixedPt F y from hy).iterate n

/-- 02.12. If H >= 0, b is a continuous finite vector drift, w is a
continuous additive driver with w(0)=0, and every reflected coordinate of start
is nonnegative, any fixed point of the reflected integral map starts exactly
at start. Unreflected coordinates remain signed. -/
theorem reflectedODE_initial {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    (hb : Continuous b) (start : I → ℝ) (w x : C(HorizonTime H, I → ℝ))
    (hw : w ⟨0, le_rfl, hH⟩ = 0)
    (hs : ∀ i, reflect i = true → 0 ≤ start i)
    (hx : reflectedPicard hH reflect b hb start w x = x) :
    x ⟨0, le_rfl, hH⟩ = start := by
  have hi : reflectedInput hH b hb start w x ⟨0, le_rfl, hH⟩ = start := by
    simp [reflectedInput, hw]
  have he := productReflection_initial hH reflect (reflectedInput hH b hb start w x)
    (by simpa only [hi] using hs)
  change reflectedPicard hH reflect b hb start w x _ = _ at he
  simpa only [hx, hi] using he

end
end MindFormal

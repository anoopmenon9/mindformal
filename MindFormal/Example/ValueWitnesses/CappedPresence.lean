import MindFormal.Example.PageFunctions

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The exact C1 trace cap used by VH1.6, with saturation at 1/25.
The polynomial is extended to negative traces only to establish regularity;
the constructed reference and native histories use nonnegative traces. -/
namespace MindFormal.ValueWitnesses.NeutralFocus
noncomputable section
open Set
open scoped NNReal Topology

/-- The source cap: 5r-(125/2)r^2 below saturation, and 1/10 above. -/
def cap (r : ℝ) : ℝ := if r ≤ 1/25 then 5*r-(125/2)*r^2 else 1/10

/-- The two polynomial/constant derivatives agree at the join. -/
def capSlope (r : ℝ) : ℝ := max (5-125*r) 0

theorem cap_polynomial {r : ℝ} (hr : r ≤ 1/25) :
    cap r = (1/10)*(2*r/(1/25)-(r/(1/25))^2) := by
  rw [cap, ite_eq_left hr]
  ring

theorem cap_plateau {r : ℝ} (hr : 1/25 ≤ r) : cap r = 1/10 := by
  by_cases he : r = 1/25
  · subst r
    norm_num [cap]
  · rw [cap, ite_eq_right (fun hle ↦ he (le_antisymm hle hr))]

theorem cap_zero : cap 0 = 0 := by norm_num [cap]

theorem cap_bounds {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cap r ∧ cap r ≤ 1/10 := by
  by_cases hs : r ≤ 1/25
  · rw [cap, ite_eq_left hs]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (r-1/25)]
  · rw [cap, ite_eq_right hs]
    norm_num

theorem cap_monotone : MonotoneOn cap (Ici 0) := by
  intro x hx y hy hxy
  by_cases hs : y ≤ 1/25
  · rw [cap, ite_eq_left (hxy.trans hs), cap, ite_eq_left hs]
    have hsum : x+y ≤ 2/25 := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 5-(125/2)*(x+y) by linarith)
    nlinarith only [hp]
  · rw [cap_plateau (le_of_not_ge hs)]
    exact (cap_bounds hx).2

theorem cap_deriv (r : ℝ) : HasDerivAt cap (capSlope r) r := by
  have hp (x : ℝ) : HasDerivAt (fun y : ℝ ↦ 5*y-(125/2)*y^2) (5-125*x) x := by
    convert ((hasDerivAt_id x).const_mul 5).sub
      (((hasDerivAt_id x).pow 2).const_mul (125/2)) using 1
    · ext y
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  rcases lt_trichotomy r (1/25) with hr | hr | hr
  · rw [capSlope, max_eq_left (by linarith)]
    apply (hp r).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr] with x hx
    exact ite_eq_left hx.le
  · subst r
    have hleft : HasDerivWithinAt cap 0 (Iic (1/25)) (1/25) := by
      have h := (hp (1/25)).hasDerivWithinAt (s := Iic (1/25))
      norm_num at h
      apply h.congr_of_mem
      · intro x hx
        exact ite_eq_left hx
      · norm_num [cap]
    have hright : HasDerivWithinAt cap 0 (Ici (1/25)) (1/25) := by
      apply (hasDerivWithinAt_const (1/25) (Ici (1/25)) (1/10 : ℝ)).congr_of_mem
      · intro x hx
        exact cap_plateau hx
      · norm_num [cap]
    have hu := hleft.union hright
    rw [Iic_union_Ici] at hu
    norm_num [capSlope]
    exact hu.hasDerivAt (by simp)
  · rw [capSlope, max_eq_right (by linarith)]
    apply (hasDerivAt_const r (1/10 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact cap_plateau hx.le

theorem cap_lipschitz : LipschitzOnWith 5 cap (Ici 0) := by
  apply (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
    (fun r _ ↦ (cap_deriv r).differentiableAt)
  intro r hr
  rw [(cap_deriv r).deriv]
  change |capSlope r| ≤ 5
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [show 0 ≤ r from hr]) (by norm_num)

theorem cap_slope_lipschitz : LipschitzWith 125 capSlope := by
  have hl : LipschitzWith 125 (fun r : ℝ ↦ 5-125*r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    rw [show (5-125*x)-(5-125*y) = -125*(x-y) by ring, abs_mul]
    norm_num
  exact hl.max_const 0

def presence (r : Unit → ℝ) : ℝ := cap (r ())

theorem presence_order :
    (∀ r, 0 ≤ r → 0 ≤ presence r) ∧
      MonotoneOn presence {r | 0 ≤ r} ∧ presence 0 = 0 := by
  refine ⟨fun r hr ↦ (cap_bounds (hr ())).1, ?_, cap_zero⟩
  intro r hr s hs hrs
  exact cap_monotone (hr ()) (hs ()) (hrs ())

theorem presence_bound (r : Unit → ℝ) (hr : 0 ≤ r) : presence r ≤ 1/10 :=
  (cap_bounds (hr ())).2

theorem presence_lipschitz : LipschitzOnWith 5 presence {r | 0 ≤ r} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro r hr s hs
  exact (cap_lipschitz.dist_le_mul (r ()) (hr ()) (s ()) (hs ())).trans
    (mul_le_mul_of_nonneg_left
      (by simpa using (LipschitzWith.eval ()).dist_le_mul r s) (by norm_num))

theorem presence_deriv (r : Unit → ℝ) :
    HasFDerivAt presence (capSlope (r ()) •
      (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r :=
  (cap_deriv (r ())).comp_hasFDerivAt r
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt

theorem presence_fderiv (r : Unit → ℝ) (hr : 0 ≤ r) :
    fderivWithin ℝ presence {r | 0 ≤ r} r =
      capSlope (r ()) • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ) :=
  (presence_deriv r).hasFDerivWithinAt.fderivWithin (orthant_uniqueDiffOn Unit r hr)

theorem presence_derivative_regular :
    LipschitzOnBalls (fderivWithin ℝ presence {r | 0 ≤ r}) {r | 0 ≤ r} := by
  let L : ℝ →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj ())
  have hf : LocallyLipschitz (fun r : Unit → ℝ ↦ capSlope (r ())) :=
    cap_slope_lipschitz.locallyLipschitz.comp (LipschitzWith.eval ()).locallyLipschitz
  have he : LocallyLipschitz (fun r : Unit → ℝ ↦ L (capSlope (r ()))) :=
    L.lipschitzWith.locallyLipschitz.comp hf
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz he {r | 0 ≤ r} R hR
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
  rw [presence_fderiv r hr.1, presence_fderiv s hs.1]
  exact hK.dist_le_mul r hr s hs

theorem presence_growth : PrimitiveGrowth presence {r | 0 ≤ r} := by
  refine ⟨1,by norm_num,fun r hr ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (presence_order.1 r hr)]
  have hb := presence_bound r hr
  nlinarith [norm_nonneg r]

/-- The source's lower slope four holds on the entire initial patch. -/
theorem cap_slope_initial {r : ℝ} (hr : r ≤ 1/125) : 4 ≤ capSlope r := by
  exact (show (4:ℝ) ≤ 5-125*r by linarith).trans (le_max_left _ _)

end
end MindFormal.ValueWitnesses.NeutralFocus

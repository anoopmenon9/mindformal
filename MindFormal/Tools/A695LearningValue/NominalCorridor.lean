import MindFormal.Tools.ForcedCorridor

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped Topology

/-- A nominal path may jump. Its nonnegative reflected coordinates and
uniform integral residual, rather than continuity of that nominal path,
bound its distance from the continuous reflection of its free integral. -/
theorem nominal_reflection_error {H : ℝ} {I : Type*} [Fintype I]
    (reflect : I → Bool) (free : C(HorizonTime H, I → ℝ))
    (y : HorizonTime H → I → ℝ) {J : ℝ} (hJ : 0 ≤ J)
    (hy : ∀ t i, reflect i = true → 0 ≤ y t i)
    (hres : ∀ t, ‖free t - y t‖ ≤ J) (t : HorizonTime H) :
    ‖productReflection reflect free t - y t‖ ≤ 2 * J := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have he (s : HorizonTime H) : |free s i - y s i| ≤ J := by
    have hh : |free s i - y s i| ≤ ‖free s - y s‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (free s - y s) i
    exact hh.trans (hres s)
  cases hi : reflect i
  · simpa [productReflection, hi, pathCoordinate, Real.norm_eq_abs] using (he t).trans (by linarith : J ≤ 2 * J)
  · have hr : floorRegulator (pathCoordinate free i) t ≤ J := by
      apply floorRegulator_le _ _ hJ
      intro s _
      have hn := hy s i hi
      have hb := (abs_le.mp (he s)).1
      change -free s i ≤ J
      linarith
    have hn := (floorReflection_nonnegative (pathCoordinate free i) t).1
    have hp : productReflection reflect free t i = free t i + floorRegulator (pathCoordinate free i) t := by
      simp [productReflection, hi, floorReflection, floorRegulatorCM, pathCoordinate]
    change ‖productReflection reflect free t i - y t i‖ ≤ 2 * J
    rw [hp, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (he t)).1, (abs_le.mp (he t)).2]

/-- Integral Gronwall with a possibly discontinuous nonnegative nominal
path. The residual J includes all nominal jumps. The resulting constant
is exactly 2*(initial error + innovation excursion + J), not an added
continuous-reference assumption or a second uncharged jump allowance. -/
theorem nominal_corridor_prefix {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (a b : I → ℝ) (w x : C(HorizonTime H, I → ℝ))
    (hx : reflectedForcing hH reflect f hf a w = x)
    (y : HorizonTime H → I → ℝ)
    {d0 dw L J : ℝ} (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hstart : ‖a - b‖ ≤ d0)
    (hy : ∀ t i, reflect i = true → 0 ≤ y t i)
    (hres : ∀ t, ‖forcingInput hH g hg b 0 t - y t‖ ≤ J)
    (T : HorizonTime H) (hdriver : ∀ s, s ≤ T → ‖w s‖ ≤ dw)
    (hfg : ∀ s : HorizonTime H, s ≤ T → ‖f s - g s‖ ≤ L * ‖x s - y s‖) :
    ∀ t, t ≤ T →
      ‖x t - y t‖ ≤ 2 * (d0 + dw + J) * Real.exp (2 * L * (t : ℝ)) ∧
      ‖x t - reflectedForcing hH reflect g hg b 0 t‖ + 2 * J ≤
        2 * (d0 + dw + J) * Real.exp (2 * L * (t : ℝ)) := by
  let z := reflectedForcing hH reflect g hg b (0 : C(HorizonTime H, I → ℝ))
  let E := runningPathNorm (x - z)
  let D : ℝ → ℝ := fun s ↦ E.IccExtend hH s + 2 * J
  have hD : Continuous D := (E.IccExtend hH).continuous.add continuous_const
  have he (t : HorizonTime H) : D t = E t + 2 * J := by
    dsimp only [D]
    have hh : E.IccExtend hH t = E t := Set.IccExtend_val hH E t
    rw [hh]
  have hz (s : HorizonTime H) : ‖z s - y s‖ ≤ 2 * J :=
    nominal_reflection_error reflect (forcingInput hH g hg b 0) y hJ hy hres s
  have hnon : ∀ s ∈ Icc 0 H, 0 ≤ D s := by
    intro s hs
    rw [he ⟨s, hs⟩]
    exact add_nonneg (runningPathNorm_ge (x - z) _ _ le_rfl).1 (by positivity)
  have hxy (s : HorizonTime H) : ‖x s - y s‖ ≤ D s := by
    rw [he]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (runningPathNorm_ge (x - z) s s le_rfl).2 (hz s))
  have hb (t : HorizonTime H) (ht : t ≤ T) :
      E t + 2 * J ≤ 2 * (d0 + dw + J) + (2 * L) * (∫ s in (0 : ℝ)..(t : ℝ), D s) := by
    have hi : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), D s :=
      intervalIntegral.integral_nonneg t.property.1
        (fun s hs ↦ hnon s ⟨hs.1, hs.2.trans t.property.2⟩)
    have hfree := forcingInput_corridor hH f g hf hg a b w 0 hL hstart t
      (fun s hs ↦ by simpa using hdriver s (hs.trans ht))
      (fun _ ↦ (0 : ℝ)) (by simp) (Δ := 0) (by simp)
      D hD hnon (by
        intro s hs
        simpa only [add_zero] using (hfg s (hs.trans ht)).trans
          (mul_le_mul_of_nonneg_left (hxy s) hL))
    have hbound : E t ≤ 2 * (d0 + dw + L * (∫ s in (0 : ℝ)..(t : ℝ), D s)) := by
      apply runningPathNorm_le (x - z) t (by positivity)
      intro s hs
      have hh := productReflection_error reflect (forcingInput hH f hf a w)
        (forcingInput hH g hg b 0) s (by positivity :
          0 ≤ d0 + dw + L * (∫ u in (0 : ℝ)..(t : ℝ), D u))
        (fun r hrs ↦ by simpa only [add_zero] using hfree r (hrs.trans hs))
      change ‖reflectedForcing hH reflect f hf a w s - z s‖ ≤ _ at hh
      rw [hx] at hh
      exact hh
    linarith
  have hgr := pathwise_integral_gronwall (H := (T : ℝ))
    (by positivity : 0 ≤ 2 * (d0 + dw + J)) (by positivity : 0 ≤ 2 * L)
    D hD (fun s hs ↦ hnon s ⟨hs.1, hs.2.trans T.property.2⟩) (by
      intro s hs
      simpa only [he ⟨s, hs.1, hs.2.trans T.property.2⟩] using
        hb ⟨s, hs.1, hs.2.trans T.property.2⟩ hs.2)
  intro t ht
  have hh := hgr t ⟨t.property.1, ht⟩
  refine ⟨(hxy t).trans hh, ?_⟩
  rw [he] at hh
  exact (add_le_add (runningPathNorm_ge (x - z) t t le_rfl).2 le_rfl).trans hh

/-- The same exact bound rules out a first exit using the continuous
proxy. Local forcing and innovation estimates are needed only while
the actual path is inside the nominal box. Physical floor faces require
no strict clearance, even if the nominal path jumps there. -/
theorem nominal_corridor_closed {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (a b : I → ℝ) (w x : C(HorizonTime H, I → ℝ))
    (hx : reflectedForcing hH reflect f hf a w = x)
    (y : HorizonTime H → I → ℝ)
    {d0 dw L J R : ℝ} (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hstart : ‖a - b‖ ≤ d0)
    (hy : ∀ t i, reflect i = true → 0 ≤ y t i)
    (hres : ∀ t, ‖forcingInput hH g hg b 0 t - y t‖ ≤ J)
    (hdriver : ∀ T, (∀ s, s ≤ T →
      ‖x s - reflectedForcing hH reflect g hg b 0 s‖ ≤ R - 2 * J) →
        ∀ s, s ≤ T → ‖w s‖ ≤ dw)
    (hlocal : ∀ s : HorizonTime H, ‖x s - y s‖ ≤ R →
      ‖f s - g s‖ ≤ L * ‖x s - y s‖)
    (hzero : ‖x ⟨0, le_rfl, hH⟩ - reflectedForcing hH reflect g hg b 0 ⟨0, le_rfl, hH⟩‖ + 2 * J < R)
    (hclose : 2 * (d0 + dw + J) * Real.exp (2 * L * H) < R) :
    ∀ t, ‖x t - y t‖ ≤ 2 * (d0 + dw + J) * Real.exp (2 * L * H) ∧ ‖x t - y t‖ < R := by
  let z := reflectedForcing hH reflect g hg b (0 : C(HorizonTime H, I → ℝ))
  have hz (s : HorizonTime H) : ‖z s - y s‖ ≤ 2 * J :=
    nominal_reflection_error reflect (forcingInput hH g hg b 0) y hJ hy hres s
  have htime (t : HorizonTime H) :
      2 * (d0 + dw + J) * Real.exp (2 * L * (t : ℝ)) ≤
        2 * (d0 + dw + J) * Real.exp (2 * L * H) := by
    gcongr
    exact t.property.2
  have hinside : ∀ t, ‖x t - z t‖ < R - 2 * J := by
    by_contra hh
    obtain ⟨t, ht⟩ := not_forall.mp hh
    obtain ⟨T, _, hT, hpre⟩ := continuousPath_first_exit hH (x - z)
      (by change ‖x _ - z _‖ < _; linarith [hzero]) ⟨t, le_of_not_gt ht⟩
    have hxy (s : HorizonTime H) (hs : s ≤ T) : ‖x s - y s‖ ≤ R := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (x s) (z s) (y s)
      have hp := hpre s hs
      change ‖x s - z s‖ ≤ R - 2 * J at hp
      linarith [hz s]
    have hb := nominal_corridor_prefix hH reflect f g hf hg a b w x hx y
      hd0 hdw hL hJ hstart hy hres T (hdriver T hpre)
      (fun s hs ↦ hlocal s (hxy s hs))
    change ‖x T - z T‖ = R - 2 * J at hT
    have hh := (hb T le_rfl).2
    change ‖x T - z T‖ + 2 * J ≤ _ at hh
    linarith [htime T]
  intro t
  have hxy (s : HorizonTime H) : ‖x s - y s‖ ≤ R := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (x s) (z s) (y s)
    linarith [hinside s, hz s]
  have hb := nominal_corridor_prefix hH reflect f g hf hg a b w x hx y
    hd0 hdw hL hJ hstart hy hres ⟨H, hH, le_rfl⟩
    (hdriver _ (fun s _ ↦ (hinside s).le)) (fun s _ ↦ hlocal s (hxy s)) t t.property.2
  exact ⟨hb.1.trans (htime t), (hb.1.trans (htime t)).trans_lt hclose⟩

end
end MindFormal.A695LearningValue

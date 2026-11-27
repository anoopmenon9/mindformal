import MindFormal.Tools.A641Practice.Query

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology

/-- A zero-start scalar activity driven by a nonnegative decreasing
target approaches its unique target balance. Only the differential
equation, rather than convergence or an order conclusion, is supplied. -/
theorem decreasing_target_flow (F x : ℝ → ℝ) {ν r : ℝ}
    (hν : 0 < ν) (hr : 0 ≤ r) (hroot : F r=r)
    (hanti : AntitoneOn F (Ici 0)) (hx : ∀ t, 0 ≤ t → 0 ≤ x t)
    (hx0 : x 0=0)
    (hdx : ∀ t, 0 ≤ t → HasDerivWithinAt x (ν*(F (x t)-x t)) (Ici 0) t) :
    (∀ t, 0 ≤ t → x t ≤ r) ∧ MonotoneOn x (Ici 0) ∧
    (∀ t, 0 ≤ t → (x t-r)^2 ≤ Real.exp (-2*ν*t)*r^2) ∧
    Tendsto x atTop (𝓝 r) := by
  have hu t (ht : 0 ≤ t) : x t ≤ r := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hc : ContinuousOn x (Icc 0 t) := fun s hs ↦
      (hdx s hs.1).continuousWithinAt.mono (Icc_subset_Ici_self)
    have hh := image_le_of_deriv_right_lt_deriv_boundary hc
      (fun s hs ↦ (hdx s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (B := fun _ ↦ r+ε) (B' := fun _ ↦ 0)
      (by rw [hx0]; linarith) (fun s ↦ hasDerivAt_const s (r+ε)) (by
        intro s hs he
        have htarget := hanti hr (hx s hs.1) (show r ≤ x s by linarith)
        rw [hroot] at htarget
        exact mul_neg_of_pos_of_neg hν (by linarith)) ⟨ht,le_rfl⟩
    exact hh
  have hm : MonotoneOn x (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hdx t ht).continuousWithinAt)
      (fun t ht ↦ (hdx t (interior_subset ht)).mono interior_subset)
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have htarget := hanti (hx t ht0) hr (hu t ht0)
    rw [hroot] at htarget
    exact mul_nonneg hν.le (by linarith [hu t ht0])
  have hE t (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ (x s-r)^2)
      (2*(x t-r)*(ν*(F (x t)-x t))) (Ici 0) t := by
    convert ((hdx t ht).sub_const r).pow 2 using 1
    ring
  have hdec t (ht : 0 ≤ t) :
      2*(x t-r)*(ν*(F (x t)-x t)) ≤ -2*ν*(x t-r)^2 := by
    have htarget := hanti (hx t ht) hr (hu t ht)
    rw [hroot] at htarget
    have hp := mul_nonpos_of_nonpos_of_nonneg
      (show x t-r ≤ 0 by linarith [hu t ht]) (show 0 ≤ F (x t)-r by linarith)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hν.le hp]
  have hw t (ht : 0 ≤ t) : HasDerivWithinAt
      (fun s ↦ Real.exp (2*ν*s)*(x s-r)^2)
      (Real.exp (2*ν*t)*(2*ν*(x t-r)^2+2*(x t-r)*(ν*(F (x t)-x t))))
      (Ici 0) t := by
    convert ((((hasDerivAt_id t).const_mul (2*ν)).exp).hasDerivWithinAt.mul (hE t ht)) using 1
    · ext s; rfl
    · dsimp only [id_eq]; ring
  have hwanti : AntitoneOn (fun t ↦ Real.exp (2*ν*t)*(x t-r)^2) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hw t ht).continuousWithinAt)
      (fun t ht ↦ (hw t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hdec t (interior_subset ht)])
  have hb t (ht : 0 ≤ t) : (x t-r)^2 ≤ Real.exp (-2*ν*t)*r^2 := by
    have hh := hwanti (mem_Ici.mpr le_rfl) ht ht
    simp only [hx0,zero_sub,neg_sq,mul_zero,Real.exp_zero,one_mul] at hh
    have hp := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-2*ν*t)).le
    have he : Real.exp (-2*ν*t)*Real.exp (2*ν*t)=1 := by
      rw [← Real.exp_add]
      rw [show -2*ν*t+2*ν*t=0 by ring,Real.exp_zero]
    simpa only [← mul_assoc,he,one_mul] using hp
  refine ⟨hu,hm,hb,?_⟩
  have hex : Tendsto (fun t : ℝ ↦ Real.exp (-2*ν*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -2*ν < 0))
  have hs : Tendsto (fun t ↦ (x t-r)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.2 ⟨0,fun t ht ↦ hb t ht⟩)
    simpa only [zero_mul] using hex.mul_const (r^2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using hsq

def queryCue (U a g z X : ℝ) : ℝ := max (z/(U+a*X)-g) 0
def queryOutcome (U a g X : ℝ) : ℝ := max (a*X/(U+a*X)-g) 0
def queryCueRoot (U a g z : ℝ) : ℝ := max (z/(U+queryRaw U a g z)-g) 0

theorem query_cue_root {U a g z : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : g*U < z) :
    0 ≤ queryCueRoot U a g z ∧
    a*queryCueRoot U a g z=queryRaw U a g z ∧
    queryCue U a g z (queryCueRoot U a g z)=queryCueRoot U a g z := by
  have he := (query_raw_fixed hU ha hg hz).1.symm
  refine ⟨le_max_right _ _,he,?_⟩
  dsimp only [queryCue,queryCueRoot]
  rw [he]

theorem query_cue_antitone {U a g z : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hz : 0 ≤ z) : AntitoneOn (queryCue U a g z) (Ici 0) := by
  intro x hx y _ hxy
  simpa only [queryCue,one_mul] using query_response_antitone (a := 1) (g := g) hU
    (by norm_num) hz (mul_nonneg ha hx) (mul_le_mul_of_nonneg_left hxy ha)

theorem query_outcome_monotone {U a g : ℝ} (hU : 0 < U) (ha : 0 ≤ a) :
    MonotoneOn (queryOutcome U a g) (Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  apply max_le_max_right 0
  apply sub_le_sub_right _ g
  rw [div_le_div_iff₀ (by positivity : 0 < U+a*x)
    (by nlinarith [mul_nonneg ha hx0,mul_le_mul_of_nonneg_left hxy ha] : 0 < U+a*y)]
  nlinarith [mul_nonneg (mul_nonneg hU.le ha) (sub_nonneg.mpr hxy)]

theorem query_flow {U a g z ν : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : g*U < z) (hν : 0 < ν) (x : ℝ → ℝ)
    (hx : ∀ t, 0 ≤ t → 0 ≤ x t) (hx0 : x 0=0)
    (hdx : ∀ t, 0 ≤ t → HasDerivWithinAt x
      (ν*(queryCue U a g z (x t)-x t)) (Ici 0) t) :
    (∀ t, 0 ≤ t → x t ≤ queryCueRoot U a g z) ∧
    MonotoneOn x (Ici 0) ∧
    (∀ t, 0 ≤ t → (x t-queryCueRoot U a g z)^2 ≤
      Real.exp (-2*ν*t)*(queryCueRoot U a g z)^2) ∧
    Tendsto x atTop (𝓝 (queryCueRoot U a g z)) := by
  have hr := query_cue_root hU ha hg hz
  exact decreasing_target_flow _ _ hν hr.1 hr.2.2
    (query_cue_antitone hU ha ((mul_nonneg hg hU.le).trans hz.le)) hx hx0 hdx

end
end MindFormal.A641Practice

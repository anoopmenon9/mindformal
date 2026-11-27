import MindFormal.Tools.A641Practice.QueryFlow

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology

theorem same_target_activity (h x y : ℝ → ℝ) (ν : ℝ) (h0 : x 0=y 0)
    (hdx : ∀ t, 0 ≤ t → HasDerivWithinAt x (ν*(h t-x t)) (Ici 0) t)
    (hdy : ∀ t, 0 ≤ t → HasDerivWithinAt y (ν*(h t-y t)) (Ici 0) t) :
    ∀ t, 0 ≤ t → x t=y t := by
  have hw t (ht : 0 ≤ t) : HasDerivWithinAt
      (fun s ↦ Real.exp (ν*s)*(x s-y s)) 0 (Ici 0) t := by
    convert ((((hasDerivAt_id t).const_mul ν).exp).hasDerivWithinAt.mul
      ((hdx t ht).sub (hdy t ht))) using 1
    · ext s; rfl
    · dsimp only [id_eq,Pi.sub_apply]; ring
  have hcont : ContinuousOn (fun s ↦ Real.exp (ν*s)*(x s-y s)) (Ici 0) :=
    fun t ht ↦ (hw t ht).continuousWithinAt
  have hd t (ht : t ∈ interior (Ici 0)) := (hw t (interior_subset ht)).mono interior_subset
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hd (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont hd (fun _ _ ↦ le_rfl)
  intro t ht
  have h1 := hmono (mem_Ici.mpr le_rfl) ht ht
  have h2 := hanti (mem_Ici.mpr le_rfl) ht ht
  have he : Real.exp (ν*t)*(x t-y t)=0 := by
    simpa only [h0,sub_self,mul_zero] using le_antisymm h2 h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _))

theorem forced_activity_upper (h y : ℝ → ℝ) {ν H : ℝ} (hν : 0 < ν)
    (hy0 : y 0=0) (htarget : ∀ t, 0 ≤ t → h t ≤ H)
    (hdy : ∀ t, 0 ≤ t → HasDerivWithinAt y (ν*(h t-y t)) (Ici 0) t) :
    ∀ t, 0 ≤ t → y t ≤ H*(1-Real.exp (-ν*t)) := by
  have hw t (ht : 0 ≤ t) : HasDerivWithinAt
      (fun s ↦ Real.exp (ν*s)*(y s-H)) (ν*Real.exp (ν*t)*(h t-H)) (Ici 0) t := by
    convert ((((hasDerivAt_id t).const_mul ν).exp).hasDerivWithinAt.mul
      ((hdy t ht).sub_const H)) using 1
    · ext s; rfl
    · dsimp only [id_eq]; ring
  have ha : AntitoneOn (fun s ↦ Real.exp (ν*s)*(y s-H)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hw t ht).continuousWithinAt)
      (fun t ht ↦ (hw t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hν.le (Real.exp_pos _).le)
      (sub_nonpos.mpr (htarget t (interior_subset ht)))
  intro t ht
  have hh := ha (mem_Ici.mpr le_rfl) ht ht
  simp only [hy0,zero_sub,mul_zero,Real.exp_zero,one_mul] at hh
  have hp := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-ν*t)).le
  have he : Real.exp (-ν*t)*Real.exp (ν*t)=1 := by
    rw [← Real.exp_add,show -ν*t+ν*t=0 by ring,Real.exp_zero]
  rw [← mul_assoc,he,one_mul] at hp
  nlinarith only [hp]

/-- A bounded target converging to H drives zero-start activity through
a positive bar at finite time exactly when H is strictly above that bar.
The proof also excludes finite entry at an equal limiting target. -/
theorem forced_activity_entry (h y : ℝ → ℝ) {ν H α : ℝ} (hν : 0 < ν)
    (hH : 0 ≤ H) (hα : 0 < α) (hy0 : y 0=0)
    (htarget : ∀ t, 0 ≤ t → h t ≤ H) (hlim : Tendsto h atTop (𝓝 H))
    (hdy : ∀ t, 0 ≤ t → HasDerivWithinAt y (ν*(h t-y t)) (Ici 0) t) :
    (∃ t, 0 ≤ t ∧ α ≤ y t) ↔ α < H := by
  constructor
  · rintro ⟨t,ht,hbar⟩
    have hb := forced_activity_upper h y hν hy0 htarget hdy t ht
    have hp := Real.exp_pos (-ν*t)
    have hyH : y t ≤ H := by nlinarith [mul_nonneg hH hp.le]
    have hHp : 0 < H := lt_of_lt_of_le hα (hbar.trans hyH)
    nlinarith [mul_pos hHp hp]
  · intro hαH
    by_contra hn
    have hsmall t (ht : 0 ≤ t) : y t < α :=
      lt_of_not_ge (fun hb ↦ hn ⟨t,ht,hb⟩)
    have hevent : ∀ᶠ t in atTop, (α+H)/2 < h t :=
      (tendsto_order.mp hlim).1 _ (by linarith)
    obtain ⟨T,hT⟩ := eventually_atTop.mp hevent
    let A := max T 0
    have hA : 0 ≤ A := le_max_right _ _
    have hAT : T ≤ A := le_max_left _ _
    let c := ν*((H-α)/2)
    have hc : 0 < c := mul_pos hν (by linarith)
    have hcont : ContinuousOn y (Ici A) := fun t ht ↦
      (hdy t (hA.trans ht)).continuousWithinAt.mono (Ici_subset_Ici.mpr hA)
    have hd t (ht : t ∈ interior (Ici A)) :
        HasDerivAt y (ν*(h t-y t)) t := by
      have htA : A < t := by simpa only [interior_Ici,mem_Ioi] using ht
      exact (hdy t (by linarith)).hasDerivAt (Ici_mem_nhds (by linarith))
    have hl t (ht : t ∈ interior (Ici A)) : c ≤ deriv y t := by
      rw [(hd t ht).deriv]
      have htA : A < t := by simpa only [interior_Ici,mem_Ioi] using ht
      have hh := hT t (by linarith)
      have hy := hsmall t (by linarith)
      dsimp only [c]
      nlinarith [mul_pos hν (show 0 < h t-y t-(H-α)/2 by linarith)]
    let B := A+(α-y A+1)/c
    have hAB : A ≤ B := by
      dsimp only [B]
      have hh := hsmall A hA
      exact le_add_of_nonneg_right (div_nonneg (by linarith) hc.le)
    have hb := (convex_Ici A).mul_sub_le_image_sub_of_le_deriv hcont
      (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt) hl
      A (mem_Ici.mpr le_rfl) B hAB hAB
    have he : c*(B-A)=α-y A+1 := by
      dsimp only [B]
      field_simp
      ring
    rw [he] at hb
    linarith [hsmall B (hA.trans hAB)]

theorem query_target_limit {U a g z ν : ℝ} (hU : 0 < U) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hz : g*U < z) (hν : 0 < ν) (x : ℝ → ℝ)
    (hx : ∀ t, 0 ≤ t → 0 ≤ x t) (hx0 : x 0=0)
    (hdx : ∀ t, 0 ≤ t → HasDerivWithinAt x
      (ν*(queryCue U a g z (x t)-x t)) (Ici 0) t) :
    (∀ t, 0 ≤ t → queryOutcome U a g (x t) ≤
      queryOutcome U a g (queryCueRoot U a g z)) ∧
    Tendsto (fun t ↦ queryOutcome U a g (x t)) atTop
      (𝓝 (queryOutcome U a g (queryCueRoot U a g z))) := by
  have hf := query_flow hU ha hg hz hν x hx hx0 hdx
  have hr := (query_cue_root hU ha hg hz).1
  refine ⟨fun t ht ↦ query_outcome_monotone hU ha (hx t ht) hr (hf.1 t ht),?_⟩
  have hden : U+a*queryCueRoot U a g z ≠ 0 := (add_pos_of_pos_of_nonneg hU (mul_nonneg ha hr)).ne'
  have hc : ContinuousAt (queryOutcome U a g) (queryCueRoot U a g z) := by
    unfold queryOutcome
    exact (((continuous_const.mul continuous_id).continuousAt.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt hden).sub_const g).max continuousAt_const
  exact hc.tendsto.comp hf.2.2.2

end
end MindFormal.A641Practice

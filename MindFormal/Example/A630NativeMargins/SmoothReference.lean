import MindFormal.Example.A630NativeMargins.Field

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

/-- A positive native interval is obtained by continuity from the fixed
initial state. There is no supplied no-contact or solved-path premise. -/
theorem reference_interior {γ : ℝ} (hγ : 0 < γ) (negative : Bool) :
    ∃ H : ℝ, 0 < H ∧ ∀ t ∈ Icc 0 H,
      1/8 < mindActivity ((reference hγ negative).state t) 0 ∧
      2/3 < raw negative ((reference hγ negative).state t) := by
  let R := reference hγ negative
  have hx : Continuous (fun t ↦ mindActivity (R.state t) 0) := by
    unfold mindActivity
    fun_prop
  have hr : Continuous (fun t ↦ raw negative (R.state t)) := by
    unfold raw mindActivity mindRelation mindTrace
    fun_prop
  have hn : {t : ℝ | 1/8 < mindActivity (R.state t) 0 ∧
      2/3 < raw negative (R.state t)} ∈ 𝓝 (0 : ℝ) := by
    apply ((isOpen_lt continuous_const hx).inter
      (isOpen_lt continuous_const hr)).mem_nhds
    change 1/8 < mindActivity ((reference hγ negative).state 0) 0 ∧
      2/3 < raw negative ((reference hγ negative).state 0)
    rw [reference_start, initial_raw]
    norm_num [start, mindActivity]
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ/2, by positivity, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2]

theorem reference_no_push {γ H : ℝ} (hγ : 0 < γ) (negative : Bool)
    (positive : ∀ t ∈ Icc 0 H, 0 < mindActivity ((reference hγ negative).state t) 0)
    {t : ℝ} (ht : t ∈ Icc 0 H) : (reference hγ negative).realPush t 0 = 0 := by
  have hk := physicalGlobal_reflection_field (reference hγ negative) 0
  have he := hk.2.2.2 0 t le_rfl ht.1 (fun s hs ↦ positive s ⟨hs.1, hs.2.trans ht.2⟩)
  rw [hk.1] at he
  exact he.symm

/-- The full native noiseless continuation solves the displayed smooth
four-coordinate ODE on its derived positive branch. -/
theorem reference_smooth_equation {γ H : ℝ} (hγ : 0 < γ) (negative : Bool)
    (branch : ∀ t ∈ Icc 0 H, 0 < mindActivity ((reference hγ negative).state t) 0 ∧
      1 / 3 < raw negative ((reference hγ negative).state t))
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    (reference hγ negative).state t = (start negative).val +
      ∫ s in (0 : ℝ)..t, smoothField γ negative ((reference hγ negative).state s) := by
  let R := reference hγ negative
  have hfield (s : ℝ) (hs : s ∈ Icc 0 H) :
      assembledDrift R.data (R.input s) (R.pulse s) (R.state s) =
        smoothField γ negative (R.state s) := by
    change assembledDrift (mind γ 1).drift (R.input s) (R.pulse s) (R.state s) = _
    rw [reference_input, reference_focus]
    apply field_eq
    · exact (physicalGlobal_coordinate_fields R).2 s hs.1 |>.2 0 ()
    · exact (branch s hs).2
  have hint : IntervalIntegrable (fun s ↦ smoothField γ negative (R.state s)) volume 0 t := by
    have hh := ((smoothField_contDiffOn γ negative 0).continuousOn.comp
      R.state.continuous.continuousOn (fun s hs ↦ (branch s hs).2)).intervalIntegrable_of_Icc
        (μ := volume) (show 0 ≤ H from ht.1.trans ht.2)
    exact hh.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
      exact Icc_subset_Icc_right ht.2)
  funext c
  have hc := physicalGlobal_coordinate_equation R t ht.1 c
  have hp := reference_no_push hγ negative (fun s hs ↦ (branch s hs).1) ht
  have hf : (∫ s in (0 : ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s) (R.state s) c) =
      ∫ s in (0 : ℝ)..t, smoothField γ negative (R.state s) c := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrFun (hfield s ⟨hs.1, hs.2.trans ht.2⟩) c
  rw [hf] at hc
  have hd : R.driver t.toNNReal = 0 := rfl
  rw [hd] at hc
  change R.realPush t 0 = 0 at hp
  change R.state t c = (start negative).val c +
    (∫ s in (0 : ℝ)..t, smoothField γ negative (R.state s)) c
  have hproj := (ContinuousLinearMap.proj c : State →L[ℝ] ℝ).intervalIntegral_comp_comm hint
  change (∫ s in (0 : ℝ)..t, smoothField γ negative (R.state s) c) =
    (∫ s in (0 : ℝ)..t, smoothField γ negative (R.state s)) c at hproj
  rw [← hproj]
  rw [show R.state 0 = (start negative).val from reference_start hγ negative] at hc
  rcases c with c | (c | (c | c))
  · simpa only [Pi.zero_apply, add_zero] using hc
  · have he : c = 0 := Subsingleton.elim _ _
    subst c
    simpa only [Pi.zero_apply, add_zero, hp] using hc
  · simpa only [Pi.zero_apply, add_zero] using hc
  · simpa only [Pi.zero_apply, add_zero] using hc

end
end MindFormal.A630NativeMargins.Learning

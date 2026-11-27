import MindFormal.Example.A595Carried.CycleFocusAlgebra
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reference_score (t : ℝ) (i : Fin 2) :
    reference.reads.scores true (reference.realPath t) i=
      mindActivity (reference.state t) i+(1/10000)*
        (Real.tanh (mindValue (reference.state t) i 0 ())-
          Real.tanh (mindValue (reference.state t) i 1 ())) := rfl

theorem reference_focus_guard (t : ℝ) (i : Fin 2) :
    reference.reads.guards true (reference.realPath t) i=
      min (mindActivity (reference.state t) i-1/20)
        (reference.reads.scores true (reference.realPath t) i) := by
  change min (_-((1/20:ℚ):ℝ)) (_-((0:ℚ):ℝ))=_
  norm_num
  rfl

theorem reference_focus_qualifies {t : ℝ} (ht : 0≤ t) (i : Fin 2) :
    0≤ reference.reads.guards true (reference.realPath t) i := by
  rw [reference_focus_guard,reference_score]
  apply le_min
  · linarith [((reference_box t ht).2.1 i).1]
  · have h0 := Real.abs_tanh_lt_one (mindValue (reference.state t) i 0 ())
    have h1 := Real.abs_tanh_lt_one (mindValue (reference.state t) i 1 ())
    linarith [((reference_box t ht).2.1 i).1,
      neg_abs_le (Real.tanh (mindValue (reference.state t) i 0 ())),
      le_abs_self (Real.tanh (mindValue (reference.state t) i 1 ()))]

theorem reference_activity_lead {t : ℝ} (ht : 0≤ t)
    (hq : ∀ s∈Ioo 0 t,reference.pulse s=heldMode (some 0)) :
    (1/10:ℝ)≤ mindActivity (reference.state t) 0-mindActivity (reference.state t) 1 := by
  rw [zero_driver_activity reference rfl 0 ht,zero_driver_activity reference rfl 1 ht]
  change (1/10:ℝ)≤ expConv reference.data.activity.ν (mindActivity (reference.state 0) 0)
    (reference.target 0) t-expConv reference.data.activity.ν (mindActivity (reference.state 0) 1)
      (reference.target 1) t
  rw [expConv_difference _ _ (reference.target_integrable 0 ht) (reference.target_integrable 1 ht)]
  apply expConv_lower_open reference.data.activity.ν_pos ht
  · rw [reference_initial]
    norm_num [initial,mindActivity]
  · exact (reference.target_integrable 0 ht).sub (reference.target_integrable 1 ht)
  · intro s hs
    exact reference_target_lead hs.1.le (hq s hs)

/-- Every IV release and winner are derived from its own preceding pulse
record. Awareness holds for both contents; score dominance decides the winner. -/
theorem reference_focuses (H : ℝ≥0) (k : ℕ) (hk : (k:ℝ)≤ H) :
    ((reference.native H true).search k).event=some ((k:ℝ),0) := by
  have hall := RetellingSeparation.native_schedule_strict (reference.native H true)
    (fun _ ↦ (0:Fin 2)) (fun m hm prev ↦ by
      have hp : reference.pause true=1 := reference_pause true
      have hmH : (m:ℝ)≤ H := by simpa only [hp,mul_one] using hm
      have hq (s : ℝ) (hs : s∈Ioo 0 (m:ℝ)) : reference.pulse s=heldMode (some 0) := by
        have hn := native_schedule_held_pulse (reference.native H true) 0 prev hs.1.le
          (by simpa only [hp,mul_one] using hs.2)
        funext i
        rw [physicalGlobal_native_focus_field reference H s
          ⟨hs.1.le,hs.2.le.trans hmH⟩ i,hn]
      have lead := reference_activity_lead (Nat.cast_nonneg m) hq
      refine ⟨?_,?_⟩
      · simpa only [hp,mul_one] using reference_focus_qualifies (Nat.cast_nonneg m) 0
      · intro j hj _
        have hj1 : j=1 := by fin_cases j <;> simp_all
        subst j
        simp only [hp,mul_one]
        rw [reference_score,reference_score,reference_values_equal (Nat.cast_nonneg m) 1 0,
          reference_values_equal (Nat.cast_nonneg m) 1 1]
        linarith)
  simpa only [reference_pause,mul_one] using hall k (by simpa only [reference_pause,mul_one] using hk)

theorem reference_pulse {t : ℝ} (ht : 0≤ t) : reference.pulse t=heldMode (some 0) := by
  let H : ℝ≥0 := ⟨t+1,by linarith⟩
  let m := ⌊t⌋₊+1
  have htm : t<(m:ℝ) := by simpa only [m,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one t
  have prev (k : ℕ) (hk : k < m) :
      ((reference.native H true).search k).event=some ((k:ℝ)*reference.pause true,0) := by
    have hkt : (k:ℝ)≤ t := by
      have hkf : k≤ ⌊t⌋₊ := by omega
      exact (by exact_mod_cast hkf : (k:ℝ)≤ (⌊t⌋₊:ℝ)).trans (Nat.floor_le ht)
    simpa only [reference_pause,mul_one] using reference_focuses H k (by
      change (k:ℝ)≤ t+1
      linarith)
  have hn := native_schedule_held_pulse (reference.native H true) 0 prev ht
    (by simpa only [reference_pause,mul_one] using htm)
  funext i
  rw [physicalGlobal_native_focus_field reference H t ⟨ht,by change t≤ t+1; linarith⟩ i,hn]

end
end MindFormal.A595Carried.Cycle

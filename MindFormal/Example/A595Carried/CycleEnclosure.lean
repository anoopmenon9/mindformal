import MindFormal.Example.A595Carried.CycleNoisyValues
import MindFormal.Example.A595Carried.CycleValueBounds
import MindFormal.Example.A595Carried.CycleNoisyFocus
import MindFormal.Run.A595Carried.GlobalComparison

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reference_norm {t : ℝ} (ht : 0≤ t) : ‖reference.state t‖≤ 6 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤ 6)).mpr
  rintro (⟨i,j⟩ | (i | (⟨i,b,τ⟩ | ⟨i,l⟩)))
  · change |mindRelation (reference.state t) i j|≤ 6
    rw [abs_le]
    constructor <;> linarith [(reference_box t ht).1 i j |>.1,(reference_box t ht).1 i j |>.2]
  · change |mindActivity (reference.state t) i|≤ 6
    have hx : 0≤ mindActivity (reference.state t) i := (reference.realPath t).property.1 i
    rw [abs_of_nonneg hx]
    exact (reference_activity_upper ht i).trans (by norm_num)
  · cases τ
    change |mindValue (reference.state t) i b ()|≤ 6
    rw [reference_values_equal ht i b]
    change |w b t|≤ 6
    rw [abs_of_nonneg (w_bounds ht b).1]
    exact (w_bounds ht b).2.trans (by norm_num)
  · cases l
    change |mindTrace (reference.state t) i ()|≤ 6
    have hx : 0≤ mindTrace (reference.state t) i () := (reference.realPath t).property.2 i ()
    rw [abs_of_nonneg hx]
    exact (reference_trace_upper ht i).trans (by norm_num)

variable (G : PhysicalGlobalData 2 2 Unit Unit) (hd : G.data=reference.data)
  (hr : G.reads=reference.reads) (hi : G.state 0=initial.val) (hp : G.pause true=1)
  (hu : ∀ t i,100≤ G.input t i ∧ G.input t i≤ 101)
  {H : ℝ≥0} {b : ℝ} (hb : 0≤ b) (hbsmall : b≤ 1/1000)
  (hn : ∀ s∈Icc (0:ℝ) H,∀ c : Coord,|G.driver s.toNNReal c|≤ b)
  (hinput : ∀ t∈Icc (0:ℝ) H,G.input t=reference.input t)

include hd hi hu hb hbsmall hn hinput in
theorem noisy_norm {t : ℝ} (ht : t∈Icc (0:ℝ) H) : ‖G.state t‖≤ 6 := by
  have hbox := noisy_box G hd hi hu hb hbsmall hn t ht
  have htrace (i : Fin 2) : mindTrace (G.state t) i ()≤ 9/10+2*b := by
    exact G.trace_le ht.1 (le_refl (9/10+2*b))
      (fun i l ↦ by rw [hi]; change (1/10:ℝ)≤ 9/10+2*b; linarith)
      (fun s hs j ↦ noisy_activity_upper G hd hi hn ⟨hs.1,hs.2.trans ht.2⟩ j) i ()
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤ 6)).mpr
  rintro (⟨i,j⟩ | (i | (⟨i,b',τ⟩ | ⟨i,l⟩)))
  · change |mindRelation (G.state t) i j|≤ 6
    rw [abs_le]
    constructor <;> linarith [(hbox.1 i j).1,(hbox.1 i j).2]
  · change |mindActivity (G.state t) i|≤ 6
    have hx : 0≤ mindActivity (G.state t) i := (G.realPath t).property.1 i
    rw [abs_of_nonneg hx]
    linarith [(hbox.2.1 i).2]
  · cases τ
    change |mindValue (G.state t) i b' ()|≤ 6
    have he := abs_le.mp (noisy_value_error G hd hi hu hb hbsmall hn hinput ht i b')
    rw [abs_le]
    constructor <;> linarith [(w_bounds ht.1 b').1,(w_bounds ht.1 b').2]
  · cases l
    change |mindTrace (G.state t) i ()|≤ 6
    have hx : 0≤ mindTrace (G.state t) i () := (G.realPath t).property.2 i ()
    rw [abs_of_nonneg hx]
    linarith [htrace i]

include hd hr hi hp hu hb hbsmall hn hinput in
theorem noisy_full_error {t : ℝ} (ht : t∈Icc (0:ℝ) H) :
    ‖G.state t-reference.state t‖≤
      2*b*Real.exp (2*(fullBoxLipschitz G.data G.regular 101 6:ℝ)*t) := by
  have hsecond (s : ℝ) (hs : s∈Icc (0:ℝ) H) : G.input s 1=100 := by
    rw [hinput s hs,reference_input_second]
  apply global_comparison G reference hd.symm (by rw [hi,reference_initial]) rfl H
    (by norm_num) (by norm_num) hb
    (fun s _ ↦ ⟨fun i ↦ (by change 0≤ G.input s i; linarith [(hu s i).1]),
      (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤ 101)).mpr (fun i ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(hu s i).1])]
        exact (hu s i).2)⟩)
    (fun s hs ↦ by
      rw [noisy_pulse G hd hr hi hp hu hb hbsmall hn hsecond hs]
      intro i
      simp only [heldMode]
      split_ifs <;> simp) hinput
    (fun s hs ↦ by rw [noisy_pulse G hd hr hi hp hu hb hbsmall hn hsecond hs,
      reference_pulse hs.1])
    (fun s hs ↦ ⟨noisy_norm G hd hi hu hb hbsmall hn hinput hs,reference_norm hs.1⟩)
    (fun s hs ↦ (pi_norm_le_iff_of_nonneg hb).mpr (fun c ↦ by
      simpa only [Real.norm_eq_abs] using hn s hs c)) t ht

end
end MindFormal.A595Carried.Cycle

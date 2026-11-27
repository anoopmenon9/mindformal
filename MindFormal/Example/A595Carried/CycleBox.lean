import MindFormal.Example.A595Carried.CycleWorld
import MindFormal.Example.A595Carried.CycleAlgebra
import MindFormal.Run.A595Carried.ZeroDriver
import MindFormal.Tools.A595Carried.IntegralBarrier
import MindFormal.Run.OwnCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reference_activity_upper {t : ℝ} (ht : 0≤ t) (i : Fin 2) :
    mindActivity (reference.state t) i≤ 9/10 := by
  rw [zero_driver_activity reference rfl i ht]
  have h := reference.targetConv_le i ht
  have hg : reference.data.activity.g=1/10 := (activity_eq 1).2.2.1
  rw [hg,reference_initial] at h
  have hi : mindActivity initial.val i≤ 1-1/10 := by
    fin_cases i <;> norm_num [initial,mindActivity]
  rw [max_eq_right hi] at h
  norm_num at h
  exact h

theorem reference_trace_upper {t : ℝ} (ht : 0≤ t) (i : Fin 2) :
    mindTrace (reference.state t) i ()≤ 9/10 := by
  exact reference.trace_le ht (le_refl (9/10))
    (fun i l ↦ by rw [reference_initial]; norm_num [initial,mindTrace])
    (fun s hs j ↦ reference_activity_upper hs.1 j) i ()

/-- Every closed relation prefix supplies positive activity and trace
lower bounds from I and D4. No prescribed presence schedule is used. -/
theorem reference_prefix_lower {t : ℝ} (_ht : 0≤ t)
    (hW : ∀ s∈Icc 0 t,∀ i j,|mindRelation (reference.state s) i j|≤ 2) :
    (∀ s∈Icc 0 t,∀ i,11/125≤ mindActivity (reference.state s) i) ∧
    (∀ s∈Icc 0 t,∀ i,11/125≤ mindTrace (reference.state s) i ()) := by
  have hx (s : ℝ) (hs : s∈Icc 0 t) (i : Fin 2) :
      11/125≤ mindActivity (reference.state s) i := by
    apply zero_driver_activity_lower reference rfl i hs.1
    · rw [reference_initial]
      fin_cases i <;> norm_num [initial,mindActivity]
    · intro a ha
      exact enclosure_target 1 (reference.state a) (reference.input a) (reference.pulse a)
        (reference_input_bounds a) (reference.pulse_mem a)
        (fun j ↦ ⟨(reference.realPath a).property.1 j,reference_activity_upper ha.1 j⟩)
        (hW a ⟨ha.1,ha.2.trans hs.2⟩) i
  refine ⟨hx,fun s hs i ↦ ?_⟩
  apply actual_trace_lower reference i () (by
    change 0<(mind 1).drift.rate ()
    rw [rate_eq]
    norm_num) hs.1
  · rw [reference_initial]
    norm_num [initial,mindTrace]
  · intro a ha
    exact hx a ⟨ha.1,ha.2.trans hs.2⟩ i

theorem reference_prefix_presence {t : ℝ} (ht : 0≤ t)
    (hW : ∀ s∈Icc 0 t,∀ i j,|mindRelation (reference.state s) i j|≤ 2)
    (s : ℝ) (hs : s∈Icc 0 t) (i : Fin 2) : actualPresence reference i s=1/10 := by
  change cap (mindTrace (reference.state s) i ())=1/10
  exact ValueWitnesses.NeutralFocus.cap_plateau
    (by linarith [(reference_prefix_lower ht hW).2 s hs i])

theorem reference_prefix_weight {t : ℝ} (ht : 0≤ t)
    (hW : ∀ s∈Icc 0 t,∀ i j,|mindRelation (reference.state s) i j|≤ 2)
    (i j : Fin 2) : 0≤ mindRelation (reference.state t) i j ∧
      mindRelation (reference.state t) i j≤ 1 := by
  let w := fun s ↦ mindRelation (reference.state s) i j
  let D := fun s ↦ assembledDrift reference.data (reference.input s)
    (reference.pulse s) (reference.state s) (.inl (i,j))
  have wc : Continuous w := (continuous_apply _).comp reference.state.continuous
  have Di : IntervalIntegrable D volume 0 t :=
    physicalGlobal_drift_coordinate_integrable reference _ le_rfl ht
  have inc (a : ℝ) (ha : a∈Icc 0 t) : w t-w a=∫ s in a..t,D s := by
    have h := physicalGlobal_increment reference (.inl (i,j)) rfl ha.1 ha.2
    have hd (u : ℝ) : reference.driver u.toNNReal (.inl (i,j))=0 := rfl
    rw [hd,hd,sub_self,add_zero] at h
    exact h
  have start : w 0=0 := by
    change mindRelation (reference.state 0) i j=0
    rw [reference_initial]
    rfl
  have hg (s : ℝ) : 0≤ actualGain reference s := by
    change 0≤ (mind 1).gain _
    exact ((admitted (by norm_num : (0:ℝ)<1)).gain_positive _
      (fun _ _ ↦ abs_nonneg _)).le
  have herr (s : ℝ) (hs : s∈Icc 0 t) :
      482/5≤ actualError reference i s ∧ actualError reference i s≤ 1028/5 := by
    have hb := enclosure_inputs 1 (reference.state s) (reference.input s) (reference.pulse s)
      (reference_input_bounds s) (reference.pulse_mem s)
      (fun l ↦ ⟨(reference.realPath s).property.1 l,reference_activity_upper hs.1 l⟩) (hW s hs)
    have hp := abs_le.mp (hb.2.1 i)
    dsimp only [actualError]
    change 482/5≤ (mind 1).drive (reference.input s i) (reference.pulse s i)
      (mindValue (reference.state s) i)-(∑ l,mindRelation (reference.state s) i l*
        mindActivity (reference.state s) l) ∧
      (mind 1).drive (reference.input s i) (reference.pulse s i)
        (mindValue (reference.state s) i)-(∑ l,mindRelation (reference.state s) i l*
          mindActivity (reference.state s) l)≤ 1028/5
    constructor <;> linarith [(hb.1 i).1,(hb.1 i).2]
  have form (s : ℝ) (hs : s∈Icc 0 t) :
      D s=actualGain reference s*writerFactor (9999/10000) (1/10)
        (mindActivity (reference.state s) i) (actualError reference i s) (w s) := by
    rw [show D s=assembledDrift reference.data (reference.input s) (reference.pulse s)
      (reference.state s) (.inl (i,j)) from rfl,actual_writer_drift,
      reference_prefix_presence ht hW s hs j]
    have hβ : reference.data.β=9999/10000 := (activity_eq 1).2.2.2
    rw [hβ]
  constructor
  · apply integral_lower ht w D wc Di inc (by rw [start])
    intro s hs hw
    rw [form s hs]
    apply mul_nonneg (hg s)
    unfold writerFactor
    have hx := (reference.realPath s).property.1 i
    have he := (herr s hs).1
    have hp : 0≤ (1/10-w s) := by linarith
    positivity
  · apply integral_upper ht w D wc Di inc (by rw [start]; norm_num)
    intro s hs hw
    rw [form s hs]
    apply mul_nonpos_of_nonneg_of_nonpos (hg s)
    unfold writerFactor
    have hx := (reference_prefix_lower ht hW).1 s hs i
    have he := (herr s hs).2
    have hm := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hw.le)
    nlinarith

/-- The reference has no relation push. Ordinary I, D4 and both II terms
close |W|<2 for every finite horizon; the stricter bound [0,1] follows. -/
theorem reference_box (t : ℝ) (ht : 0≤ t) :
    (∀ i j,0≤ mindRelation (reference.state t) i j ∧ mindRelation (reference.state t) i j≤ 1) ∧
    (∀ i,11/125≤ mindActivity (reference.state t) i ∧ mindActivity (reference.state t) i≤ 9/10) ∧
    (∀ i,11/125≤ mindTrace (reference.state t) i () ∧ mindTrace (reference.state t) i ()≤ 9/10) := by
  let H : ℝ≥0 := ⟨t,ht⟩
  have hW := continuous_prefix_barrier (T := H)
    (fun s : ℝ≥0 ↦ fun ij : Fin 2 × Fin 2 ↦ |mindRelation (reference.state s) ij.1 ij.2|)
    (fun _ ↦ 2)
    (fun ij ↦ (((continuous_apply _).comp reference.state.continuous).comp
      continuous_subtype_val).abs)
    (fun ij ↦ by rw [show ((0:ℝ≥0):ℝ)=0 from rfl,reference_initial]; norm_num [initial,mindRelation])
    (fun T _ hp s hs ij ↦ by
      have hw (a : ℝ) (ha : a∈Icc (0:ℝ) (s:ℝ)) (i j : Fin 2) :
          |mindRelation (reference.state a) i j|≤ 2 :=
        hp ⟨a,ha.1⟩ (show (⟨a,ha.1⟩:ℝ≥0)≤ T from ha.2.trans (show (s:ℝ)≤ T from hs)) (i,j)
      have h := reference_prefix_weight s.coe_nonneg hw ij.1 ij.2
      rw [abs_of_nonneg h.1]
      linarith [h.2])
  have allW (a : ℝ) (ha : a∈Icc 0 t) (i j : Fin 2) :
      |mindRelation (reference.state a) i j|≤ 2 :=
    (hW ⟨a,ha.1⟩ ha.2 (i,j)).le
  exact ⟨fun i j ↦ reference_prefix_weight ht allW i j,
    fun i ↦ ⟨(reference_prefix_lower ht allW).1 t ⟨ht,le_rfl⟩ i,reference_activity_upper ht i⟩,
    fun i ↦ ⟨(reference_prefix_lower ht allW).2 t ⟨ht,le_rfl⟩ i,reference_trace_upper ht i⟩⟩

end
end MindFormal.A595Carried.Cycle

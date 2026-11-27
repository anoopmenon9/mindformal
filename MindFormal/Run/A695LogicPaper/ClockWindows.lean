import MindFormal.Run.GroupsWorld.CompleteNative
import MindFormal.Tools.A695LogicPaper.ClockHorizon

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration ClockHorizon
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def restrictWindow (r : ObservedContinuation μ ℱ A N n V Λ J)
    {S T : ℝ≥0} (hST : S ≤ T) (w : r.EquationWindow hB T) : r.EquationWindow hB S where
  time ω := min S (w.time ω)
  stopping := by
    simpa only [WithTop.coe_min] using (isStoppingTime_const ℱ S).min w.stopping
  time_le _ := min_le_left _ _
  drift := w.drift
  drift_predictable := w.drift_predictable
  drift_square a := (w.drift_square a).mono_measure (predMeasure_mono hST)
  rows a i := horizonRow hST (w.rows a i)
  drift_native := by
    filter_upwards [w.drift_native] with ω hn
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hST) hn,
      ae_restrict_mem measurableSet_Ioc] with t ht hm a
    simpa only [le_min_iff,hm.2,true_and] using ht a
  rows_native := by
    have hc := ae_sections (ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
      ae_all_iff.mpr fun j ↦ horizonRestrict_ae hST (w.rows a i j))
    filter_upwards [w.rows_native,hc] with ω hn hc
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hST) hn,
      hc,ae_restrict_mem measurableSet_Ioc] with t ht hc hm a i j
    exact (hc a i j).trans (by simpa only [le_min_iff,hm.2,true_and] using ht a i j)
  equation := by
    have hc := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_horizon hB hST (w.rows a i)
    filter_upwards [w.equation,hc] with ω he hc a t ht
    have hm : min t (min S (w.time ω))=min t (w.time ω) := by
      rw [← min_assoc,min_eq_left ht]
    have hd : driftPath (w.drift a) S t ω=driftPath (w.drift a) T t ω := by
      simp only [driftPath,min_eq_left ht,min_eq_left (ht.trans hST)]
    change r.path a (min t (min S (w.time ω))) ω=_
    rw [hm,he a t (ht.trans hST),← hd]
    congr 1
    funext i
    exact ((hc a i t).trans (congrFun (congrArg (rowCont hB T (w.rows a i))
      (min_eq_left ht)) ω)).symm

/-- Extend only a stopped equation's integrands by zero; the physical
path and its normal push continue unchanged. -/
def extendWindow (r : ObservedContinuation μ ℱ A N n V Λ J)
    {S T : ℝ≥0} (hST : S ≤ T) (w : r.EquationWindow hB S) : r.EquationWindow hB T where
  time := w.time
  stopping := w.stopping
  time_le ω := (w.time_le ω).trans hST
  drift a := (cut S).indicator (w.drift a)
  drift_predictable a := (w.drift_predictable a).indicator (cut_measurable S)
  drift_square a := memLp_extend hST (w.drift_square a)
  rows a i := extendRow hST (w.rows a i)
  drift_native := by
    filter_upwards [w.drift_native] with ω hn
    filter_upwards [lift_time hST hn,ae_restrict_mem measurableSet_Ioc] with t hn ht a
    by_cases hs : t ≤ S
    · rw [indicator_of_mem (show (t,ω) ∈ cut S from ⟨⟨ht.1,hs⟩,mem_univ _⟩)]
      exact hn ⟨ht.1,hs⟩ a
    · rw [indicator_of_notMem (show (t,ω) ∉ cut S from fun h ↦ hs h.1.2)]
      simp only [ite_eq_right (show ¬t ≤ w.time ω from fun h ↦ hs (h.trans (w.time_le ω)))]
  rows_native := by
    have hc := ae_sections (ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
      ae_all_iff.mpr fun j ↦ extendLp_ae hST (w.rows a i j))
    filter_upwards [w.rows_native,hc] with ω hn hc
    filter_upwards [lift_time hST hn,hc,ae_restrict_mem measurableSet_Ioc] with t hn hc ht a i j
    change extendLp hST (w.rows a i j) (t,ω)=_
    rw [hc a i j]
    by_cases hs : t ≤ S
    · rw [indicator_of_mem (show (t,ω) ∈ cut S from ⟨⟨ht.1,hs⟩,mem_univ _⟩)]
      exact hn ⟨ht.1,hs⟩ a i j
    · rw [indicator_of_notMem (show (t,ω) ∉ cut S from fun h ↦ hs h.1.2)]
      simp only [ite_eq_right (show ¬t ≤ w.time ω from fun h ↦ hs (h.trans (w.time_le ω)))]
  equation := by
    have hc := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_extend hB hST (w.rows a i)
    filter_upwards [w.equation,hc] with ω he hc a t ht
    have hm : min (min t S) (w.time ω)=min t (w.time ω) := by
      rw [min_assoc,min_eq_right (w.time_le ω)]
    have hd : driftPath ((cut S).indicator (w.drift a)) T t ω=
        driftPath (w.drift a) S (min t S) ω := by
      unfold driftPath
      rw [min_eq_left ht,min_eq_left (min_le_right t S)]
      have heq : (fun s ↦ (cut S).indicator (w.drift a) (s,ω))=
          (Ioc 0 S).indicator (fun s ↦ w.drift a (s,ω)) := by
        funext s
        by_cases hs : s ∈ Ioc 0 S <;> simp [ClockHorizon.cut,hs]
      rw [heq,setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc]
      simp only [max_self]
    have h := he a (min t S) (min_le_right t S)
    rw [hm] at h
    change r.path a (min t (w.time ω)) ω=_
    rw [hd,h]
    congr 1
    funext i
    rw [hc a i t,rowCont_min]

def rewindow (r : ObservedContinuation μ ℱ A N n V Λ J) {S : ℝ≥0}
    (T : ℝ≥0) (w : r.EquationWindow hB S) : r.EquationWindow hB T :=
  if h : T ≤ S then restrictWindow r h w else extendWindow r (le_of_not_ge h) w

theorem rewindow_time (r : ObservedContinuation μ ℱ A N n V Λ J) {S : ℝ≥0}
    (T : ℝ≥0) (w : r.EquationWindow hB S) (ω : Ω) :
    (rewindow r T w).time ω=min T (w.time ω) := by
  unfold rewindow
  split
  · rfl
  · exact (min_eq_right ((w.time_le ω).trans (le_of_not_ge ‹¬T ≤ S›))).symm

end
end MindFormal.A695LogicPaper.ClockTransport

import MindFormal.Example.ChoicePreparations.CycleInvariant

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)
variable {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z)
variable (hb : ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t))
variable (hn : ∀ t ∈ Icc (0:ℝ) (3/10), ∀ c,
      |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c)
include hz hb hn

theorem actual_growth {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10))
    (hbt : ((experiment G hG m).supportHistory z).targetConv (right m) t ≤ 53/200) :
    ((experiment G hG m).supportHistory z).targetConv (right m) t+11/1000 ≤
      ((experiment G hG m).supportHistory z).target (right m) t := by
  let D := (experiment G hG m).supportHistory z
  have hl := actual_loads G hG m hz hb hn ht
  have hi := invariant G hG m hz hb hn t ht
  have hR0 := rest_nonneg m (D.J t) (fun i ↦ load_nonnegative G hG m z i t)
  have h := winner_growth hi.1 ⟨(filter_bounds G hG m z (right m) ht.1).1,hbt⟩
    (load_nonnegative G hG m z (left m) t) (load_nonnegative G hG m z (right m) t)
    ⟨hR0, rest_bound G hG m hz hb hn ht⟩ hl.2.1 hl.2.2.1
  rw [← target_formula G hG m z (right m) t] at h
  exact h

/-- The selected exact filter reaches .265 by .25. This uses its whole
integral equation; no first-hit or progress condition is assumed. -/
theorem reaches : ∃ s ∈ Icc (0:ℝ) (1/4),
    53/200 ≤ ((experiment G hG m).supportHistory z).targetConv (right m) s := by
  let D := (experiment G hG m).supportHistory z
  by_contra he
  push Not at he
  have hne : ∀ s ∈ Icc (0:ℝ) (1/4), D.targetConv (right m) s < 53/200 := he
  have hi : (∫ _s in (0:ℝ)..(1/4:ℝ), (11/10:ℝ)) ≤
      ∫ s in (0:ℝ)..(1/4:ℝ), 100*(D.target (right m) s-D.targetConv (right m) s) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const (filter_drift_integrable G hG m z (right m) le_rfl (by norm_num))
    intro s hs
    have hg := actual_growth G hG m hz hb hn ⟨hs.1, by linarith [hs.2]⟩ (hne s hs).le
    change D.targetConv (right m) s+11/1000 ≤ D.target (right m) s at hg
    linarith
  have hinc := filter_increment G hG m z (right m) (a := 0) (t := 1/4) le_rfl (by norm_num)
  change D.targetConv (right m) (1/4)-D.targetConv (right m) 0 = _ at hinc
  have hzero : D.targetConv (right m) 0=0 := filter_zero G hG m z (right m)
  rw [hzero] at hinc
  norm_num at hi hinc
  have hend := hne (1/4) ⟨by norm_num, le_rfl⟩
  linarith

/-- Once the selected filter reaches .265, its positive full-target
drift prevents it from crossing down through that level. -/
theorem stays_above {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 3/10)
    (hstart : 53/200 ≤ ((experiment G hG m).supportHistory z).targetConv (right m) s) :
    53/200 ≤ ((experiment G hG m).supportHistory z).targetConv (right m) t := by
  let D := (experiment G hG m).supportHistory z
  have h := integral_cap hst (fun r ↦ -D.targetConv (right m) r)
    (fun r ↦ -(100*(D.target (right m) r-D.targetConv (right m) r)))
    (((filter_continuous G hG m z (right m) (hs.trans hst)).mono
      (Icc_subset_Icc hs le_rfl)).neg)
    ((filter_drift_integrable G hG m z (right m) hs hst).neg)
    (fun r hr ↦ by
      rw [intervalIntegral.integral_neg]
      have hh := filter_increment G hG m z (right m) (hs.trans hr.1) hr.2
      change D.targetConv (right m) t-D.targetConv (right m) r = _ at hh
      linarith)
    (c := -(53/200)) (by linarith)
    (fun r hr hp ↦ by
      have hg := actual_growth G hG m hz hb hn ⟨hs.trans hr.1, hr.2.trans ht⟩ (by linarith)
      change D.targetConv (right m) r+11/1000 ≤ D.target (right m) r at hg
      linarith)
  linarith

theorem actual_loser_zero {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 3/10)
    (hstart : 53/200 ≤ ((experiment G hG m).supportHistory z).targetConv (right m) s) :
    ((experiment G hG m).supportHistory z).J t (left m)=0 ∧
      ((experiment G hG m).supportHistory z).target (left m) t=0 := by
  let D := (experiment G hG m).supportHistory z
  have htH : t ∈ Icc (0:ℝ) (3/10) := ⟨hs.trans hst,ht⟩
  have hl := actual_loads G hG m hz hb hn htH
  have hA := (invariant G hG m hz hb hn t htH).1
  have hB := stays_above G hG m hz hb hn hs hst ht hstart
  have hJ : D.J t (left m)=0 := loser_zero hA hB
    (load_nonnegative G hG m z (left m) t) hl.2.1
  refine ⟨hJ, ?_⟩
  rw [target_formula]
  change max (D.J t (left m)/_-1/10) 0 = 0
  rw [hJ]
  norm_num

end
end MindFormal.ChoicePreparations.Cycle

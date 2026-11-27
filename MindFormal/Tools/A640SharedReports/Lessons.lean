import MindFormal.Tools.A640SharedReports.TeachingArithmetic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Completed disjoint physical lesson intervals are contained in the
candidate horizon. Retention losses are charged separately through this
whole horizon; lessons need not be contiguous. -/
theorem completed_lesson_dose {I:Type*} [Fintype I] {H omega duration:ℝ}
    (mu:ℝ→ℝ) (left right:I→ℝ) (hH:0 ≤ H)
    (hm:IntervalIntegrable mu volume 0 H)
    (hm0:∀ s∈Icc (0:ℝ) H,0 ≤ mu s)
    (ho:0 ≤ omega)
    (bounds:∀ i,0 ≤ left i ∧ left i ≤ right i ∧ right i ≤ H)
    (disjoint:Pairwise (fun i j ↦ Disjoint (Ioc (left i) (right i)) (Ioc (left j) (right j))))
    (length:∀ i,duration ≤ right i-left i)
    (floor:∀ i,∀ s∈Icc (left i) (right i),omega ≤ mu s) :
    (Fintype.card I:ℝ)*omega*duration ≤ ∫ s in (0:ℝ)..H,mu s := by
  have sub (i:I) : Ioc (left i) (right i) ⊆ Ioc (0:ℝ) H :=
    Ioc_subset_Ioc (bounds i).1 (bounds i).2.2
  have hsub: (⋃ i,Ioc (left i) (right i)) ⊆ Ioc (0:ℝ) H :=
    iUnion_subset sub
  have hmi:IntegrableOn mu (Ioc (0:ℝ) H):=hm.1
  have hlesson (i:I) : omega*duration ≤ ∫ s in left i..right i,mu s := by
    have hab:IntervalIntegrable mu volume (left i) (right i):=hm.mono_set (by
      rw [uIcc_of_le (bounds i).2.1,uIcc_of_le hH]
      exact Icc_subset_Icc (bounds i).1 (bounds i).2.2)
    have hh:=intervalIntegral.integral_mono_on (bounds i).2.1
      (intervalIntegrable_const : IntervalIntegrable (fun _ :ℝ ↦ omega) volume (left i) (right i))
      hab (floor i)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    exact (mul_le_mul_of_nonneg_left (length i) ho).trans (by nlinarith only [hh])
  have hs: (∑ i,∫ s in left i..right i,mu s) ≤ ∫ s in (0:ℝ)..H,mu s := by
    simp_rw [intervalIntegral.integral_of_le (bounds _).2.1]
    rw [← integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) disjoint
      (fun i ↦ hmi.mono_set (sub i)),intervalIntegral.integral_of_le hH]
    exact setIntegral_mono_set hmi
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hm0 s ⟨hs.1.le,hs.2⟩)
      (Filter.Eventually.of_forall hsub)
  have hl:=Finset.sum_le_sum (fun i (_:i∈Finset.univ) ↦ hlesson i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hl
  nlinarith only [hl,hs]

/-- The ceiling choice provides the required dose from actual completed
lessons, including zero or negative required doses. -/
theorem completed_lesson_threshold {H dose omega duration:ℝ}
    (mu:ℝ→ℝ) (ho:0<omega) (hd:0<duration)
    (left right:Fin ⌈dose/(omega*duration)⌉₊→ℝ) (hH:0 ≤ H)
    (hm:IntervalIntegrable mu volume 0 H) (hm0:∀ s∈Icc (0:ℝ) H,0 ≤ mu s)
    (bounds:∀ i,0 ≤ left i ∧ left i ≤ right i ∧ right i ≤ H)
    (disjoint:Pairwise (fun i j ↦ Disjoint (Ioc (left i) (right i)) (Ioc (left j) (right j))))
    (length:∀ i,duration ≤ right i-left i)
    (floor:∀ i,∀ s∈Icc (left i) (right i),omega ≤ mu s) :
    dose ≤ ∫ s in (0:ℝ)..H,mu s := by
  have hh:=completed_lesson_dose mu left right hH hm hm0 ho.le bounds disjoint length floor
  simp only [Fintype.card_fin] at hh
  exact (lesson_ceil ho hd).trans hh

end
end MindFormal.A640SharedReports

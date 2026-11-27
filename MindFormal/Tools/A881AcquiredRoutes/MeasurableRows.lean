import MindFormal.Tools.ReceiptTiming.LinearSystem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
set_option linter.style.header false

/-! The existing finite linear solver also supplies absolute continuity
and almost-everywhere derivatives for calendar drives with jumps. No new
solver or stochastic law is introduced. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

variable {I : Type*} [Fintype I]

theorem measurable_row_solution {H B M : ℝ} (hH : 0 ≤ H)
    (A : ℝ → I → I → ℝ) (f : ℝ → I → ℝ)
    (hA : Measurable A) (hf : Measurable f) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hAb : ∀ t ∈ Icc 0 H, ‖A t‖ ≤ B) (hfb : ∀ t ∈ Icc 0 H, ‖f t‖ ≤ M)
    (start : I → ℝ) :
    ∃ w : ℝ → I → ℝ, Continuous w ∧ w 0 = start ∧
      (∀ i, AbsolutelyContinuousOnInterval (fun t => w t i) 0 H) ∧
      (∀ t ∈ Icc 0 H, w t = start + ∫ s in (0 : ℝ)..t,
        ReceiptTiming.matrixApply (A s) (w s) + f s) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 H),
        deriv (fun s => w s i) t = ReceiptTiming.matrixApply (A t) (w t) i + f t i) := by
  obtain ⟨x, hx⟩ := ReceiptTiming.linear_system_exists hH A f hA hf hB hM hAb hfb start
  let w := x.IccExtend hH
  let b := fun t v => ReceiptTiming.matrixApply (A t) v + f t
  let L : ℝ≥0 := (Fintype.card I : ℝ≥0) * ⟨B, hB⟩
  have hL (t) (ht : t ∈ Icc 0 H) : LipschitzWith L (b t) := by
    apply LipschitzWith.of_dist_le_mul
    intro v z
    simp only [b, dist_eq_norm, add_sub_add_right_eq_sub, ← ReceiptTiming.matrixApply_sub]
    apply (ReceiptTiming.matrixApply_bound (A t) (v - z)).trans
    change (Fintype.card I : ℝ) * ‖A t‖ * ‖v - z‖ ≤
      (Fintype.card I : ℝ) * B * ‖v - z‖
    gcongr
    exact hAb t ht
  have hm : Measurable (Function.uncurry b) := by
    unfold b Function.uncurry ReceiptTiming.matrixApply
    fun_prop
  have hb (t) (ht : t ∈ Icc 0 H) : ‖b t 0‖ ≤ M := by
    have hz : ReceiptTiming.matrixApply (A t) 0 = 0 := by
      ext i
      simp [ReceiptTiming.matrixApply]
    simpa only [b, hz, zero_add] using hfb t ht
  have hi : IntervalIntegrable (fun t => b t (w t)) volume 0 H :=
    timeDrift_intervalIntegrable hH b hm hL M hb x
  have heq (t) (ht : t ∈ Icc 0 H) :
      w t = start + ∫ s in (0 : ℝ)..t, b s (w s) := by
    exact (Set.IccExtend_val hH x ⟨t, ht⟩).trans (hx ⟨t, ht⟩)
  have hic (i : I) : IntervalIntegrable (fun t => b t (w t) i) volume 0 H :=
    ⟨(ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).integrable_comp hi.1,
      (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).integrable_comp hi.2⟩
  have heqc (i : I) (t) (ht : t ∈ Icc 0 H) :
      w t i = start i + ∫ s in (0 : ℝ)..t, b s (w s) i := by
    have hs : uIcc (0 : ℝ) t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl ht.2
    rw [heq t ht, Pi.add_apply]
    congr 1
    exact ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
      (hi.mono_set hs)).symm
  refine ⟨w, (x.IccExtend hH).continuous, ?_, ?_, heq, ?_⟩
  · simpa using heq 0 ⟨le_rfl, hH⟩
  · intro i
    apply ((LipschitzWith.const (start i)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((hic i).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
    intro t ht
    rw [uIcc_of_le hH] at ht
    exact (heqc i t ht).symm
  · intro i
    have hd := (hic i).ae_hasDerivAt_integral
    have hdi : ∀ᵐ t ∂volume.restrict (Ioc 0 H),
        t ∈ Ioo 0 H ∧
        (t ∈ uIcc 0 H → ∀ c ∈ uIcc 0 H,
          HasDerivAt (fun t => ∫ s in c..t, b s (w s) i) (b t (w t) i) t) := by
      filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (show ∀ᵐ t : ℝ ∂volume, t ≠ H by
          exact ae_iff.mpr (by simp))] with t ht hm hn
      exact ⟨⟨hm.1, lt_of_le_of_ne hm.2 hn⟩, ht⟩
    filter_upwards [hdi] with t ht
    have hder := (ht.2 (by rw [uIcc_of_le hH]; exact ⟨ht.1.1.le, ht.1.2.le⟩)
      0 left_mem_uIcc).const_add (start i)
    have hevent : (fun s => w s i) =ᶠ[nhds t]
        (fun s => start i + ∫ u in (0 : ℝ)..s, b u (w u) i) := by
      filter_upwards [Ioo_mem_nhds ht.1.1 ht.1.2] with s hs
      exact heqc i s ⟨hs.1.le, hs.2.le⟩
    exact (hder.congr_of_eventuallyEq hevent).deriv

end
end MindFormal.A881AcquiredRoutes

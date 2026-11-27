import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set Filter
open scoped Topology

/-- A strict derivative at a zero gives a finite right interval of strict
sign. This uses the derivative limit, rather than assigning an ODE path. -/
theorem positive_after_zero {g : ℝ → ℝ} {c : ℝ} (hg : HasDerivAt g c 0)
    (hg0 : g 0=0) (hc : 0<c) : ∃ h>0,∀ t∈Ioo 0 h,0<g t := by
  have he := hg.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hc)
  obtain ⟨h,hh,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨h,hh,fun t ht ↦ ?_⟩
  have hp := hs ht
  simp only [zero_add,hg0,sub_zero,smul_eq_mul] at hp
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht.1)).mp hp

/-- A full native first-derivative equation and a strict second sign at
the entering state imply a finite strict state comparison. -/
theorem second_sign_positive {f g : ℝ → ℝ} {H c : ℝ} (hH : 0<H)
    (hf : ContinuousOn f (Icc 0 H)) (hf0 : f 0=0)
    (hfg : ∀ t∈Ioo 0 H,HasDerivAt f (g t) t)
    (hg : HasDerivAt g c 0) (hg0 : g 0=0) (hc : 0<c) :
    ∃ h,0<h ∧ h<H ∧ ∀ t∈Ioc 0 h,0<f t := by
  obtain ⟨s,hs,hpos⟩ := positive_after_zero hg hg0 hc
  let h := min s H/2
  have hh : 0<h := by dsimp only [h];positivity
  have hhs : h<s := by dsimp only [h];linarith [min_le_left s H]
  have hhH : h<H := by dsimp only [h];linarith [min_le_right s H]
  have hmono : StrictMonoOn f (Icc 0 h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 h) (hf.mono (Icc_subset_Icc le_rfl hhH.le))
    intro t ht
    rw [interior_Icc] at ht
    rw [(hfg t ⟨ht.1,ht.2.trans hhH⟩).deriv]
    exact hpos t ⟨ht.1,ht.2.trans hhs⟩
  refine ⟨h,hh,hhH,fun t ht ↦ ?_⟩
  have hp := hmono ⟨le_rfl,hh.le⟩ ⟨ht.1.le,ht.2⟩ ht.1
  rwa [hf0] at hp

end
end MindFormal.A640Settings

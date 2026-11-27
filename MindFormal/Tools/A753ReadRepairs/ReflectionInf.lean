import MindFormal.Tools.Skorokhod
import Mathlib.Topology.ContinuousMap.Ordered

set_option linter.style.header false

/-! The floor reflection of a continuous path as its value minus the running minimum with zero, for
any real function agreeing with the path on the horizon. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set

theorem floorReflection_sInf {H : ℝ} (hH : 0 ≤ H) (f : C(HorizonTime H, ℝ)) (G : ℝ → ℝ)
    (hfG : ∀ s : HorizonTime H, f s = G s) (z : HorizonTime H) :
    floorReflection f z = G z - min 0 (sInf (G '' Icc 0 (z : ℝ))) := by
  change f z + floorRegulator f z = _
  rw [hfG]
  congr 1
  have hcont : ContinuousOn G (Icc 0 (z : ℝ)) := by
    intro w hw
    have he : ∀ v ∈ Icc (0 : ℝ) (z : ℝ), G v = f.IccExtend hH v := by
      intro v hv
      simp only [ContinuousMap.coe_IccExtend]
      rw [Set.IccExtend_of_mem hH _ ⟨hv.1, hv.2.trans z.2.2⟩, hfG]
    exact ((f.IccExtend hH).continuous.continuousWithinAt).congr he (he w hw)
  obtain ⟨w0, hw0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr z.2.1) hcont
  have hinf : sInf (G '' Icc 0 (z : ℝ)) = G w0 :=
    (IsLeast.csInf_eq ⟨⟨w0, hw0, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩)
  rw [hinf]
  let s0 : HorizonTime H := ⟨w0, hw0.1, hw0.2.trans z.2.2⟩
  apply le_antisymm
  · apply floorRegulator_le f z (by simp only [neg_nonneg]; exact min_le_left _ _)
    intro s hs
    have hsz : (s : ℝ) ∈ Icc 0 (z : ℝ) := ⟨s.2.1, hs⟩
    rw [hfG]
    have := isMinOn_iff.mp hmin _ hsz
    linarith [min_le_right (0 : ℝ) (G w0)]
  · have h := floorRegulator_ge f s0 z (show s0 ≤ z from hw0.2)
    have hs0 : f s0 = G w0 := hfG s0
    rw [hs0] at h
    rcases le_total 0 (G w0) with hg | hg
    · rw [min_eq_left hg, neg_zero]
      exact (le_max_right _ _).trans h
    · rw [min_eq_right hg]
      exact (le_max_left _ _).trans h

end
end MindFormal.A753ReadRepairs

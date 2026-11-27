import MindFormal.Example.A695LearningValue.LargeFace
import MindFormal.Example.A695LearningValue.NeutralFace

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem mature_from (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s + 2 ≤ t)
    (hT : ∀ z ∈ Ioc s t, 2 / 25 ≤ target eps winner a i z) :
    3/50 < x eps winner a i t ∧ 1/25 < r eps winner a i t := by
  have hst' : s ≤ t := by linarith
  have hx := activity_lower_from eps winner a i hs hst' hT
  have hr := trace_lower_from eps winner a i hs hst' hT
  have he : Real.exp (-(t-s)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have hfun : AntitoneOn (fun z : ℝ ↦ (1+z)*Real.exp (-z)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (by fun_prop)
      (f' := fun z ↦ -z*Real.exp (-z))
    · intro z _
      apply HasDerivAt.hasDerivWithinAt
      convert (((hasDerivAt_id z).const_add 1).mul (hasDerivAt_neg z).exp) using 1
      · ext u
        simp only [Pi.mul_apply,id_eq]
      · simp only [id_eq]
        ring
    · intro z hz
      have hz0 : 0 ≤ z := interior_subset hz
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hm := hfun (show (2:ℝ) ∈ Ici 0 by norm_num)
    (show t-s ∈ Ici 0 by change 0 ≤ t-s; linarith) (by linarith : 2 ≤ t-s)
  norm_num only [show (1:ℝ)+2=3 by norm_num] at hm
  constructor <;> nlinarith [Neutral.exp_neg_two_lt]

theorem mature_activity (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {T t : ℝ} (ht : switchTime + 2 ≤ t) (htT : t ≤ T)
    (hW : ∀ s ∈ Icc 0 T, ∀ i j, |w eps winner a i j s| ≤ 2) (i : Fin 2) :
    3/50 < x eps winner a i t ∧ 1/25 < r eps winner a i t := by
  exact mature_from eps winner a i (by linarith [switchTime_ge_two]) ht (by
    intro s hs
    exact target_high eps winner a ha hs.1.le
      (hW s ⟨by linarith [hs.1,switchTime_ge_two],hs.2.trans htT⟩) i)

end
end MindFormal.A695LearningValue.Large

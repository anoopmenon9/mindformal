import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a right differentiable path by its entering tangent. The
extension is only a calculus device; its nonnegative-time path is exact. -/
def tangentExtension (f : ℝ → E) (v : E) (t : ℝ) : E :=
  if 0≤t then f t else f 0+t • v

theorem tangentExtension_nonnegative (f : ℝ → E) (v : E) {t : ℝ} (ht : 0≤t) :
    tangentExtension f v t=f t := by simp only [tangentExtension,ite_eq_left ht]

theorem tangentExtension_hasDerivAt {f : ℝ → E} {v : E}
    (hf : HasDerivWithinAt f v (Ici 0) 0) :
    HasDerivAt (tangentExtension f v) v 0 := by
  have hr : HasDerivWithinAt (tangentExtension f v) v (Ici 0) 0 :=
    hf.congr (fun _ ht ↦ tangentExtension_nonnegative f v ht) (by simp [tangentExtension])
  have hl : HasDerivWithinAt (tangentExtension f v) v (Iic 0) 0 := by
    have hh : HasDerivAt (fun t : ℝ ↦ f 0+t • v) v 0 := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (f 0)
    apply hh.hasDerivWithinAt.congr
    · intro t ht
      dsimp only [tangentExtension]
      split_ifs with hn
      · have : t=0 := le_antisymm ht hn
        simp only [this,zero_smul,add_zero]
      · rfl
    · simp [tangentExtension]
  have h := hr.union hl
  have hu : Ici (0:ℝ) ∪ Iic 0=univ := by
    ext t
    simp only [mem_union,mem_Ici,mem_Iic,mem_univ,iff_true]
    exact le_total 0 t
  rwa [hu,hasDerivWithinAt_univ] at h

end
end MindFormal.A640Settings

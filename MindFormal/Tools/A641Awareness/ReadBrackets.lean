import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness

theorem read_lower_bracket (f : ℝ → ℝ) {m x e L : ℝ}
    (hm : 0≤ m) (he : 0≤ e) (hL : 0≤ L) (hx : m-e≤ x)
    (mono : MonotoneOn f (Set.Ici 0))
    (lip : |f (max (m-e) 0)-f m|≤ L*|max (m-e) 0-m|) :
    f m-L*e≤ f (max x 0) := by
  let z := max (m-e) 0
  have hz0 : 0≤ z := le_max_right _ _
  have hzm : z≤ m := max_le (by linarith) hm
  have hzx : z≤ max x 0 := max_le_max hx le_rfl
  have hzerr : |z-m|≤ e := abs_le.mpr ⟨by dsimp [z]; linarith [le_max_left (m-e) 0],by linarith⟩
  have hh := (abs_le.mp (lip.trans (mul_le_mul_of_nonneg_left hzerr hL))).1
  have hmon := mono hz0 (le_max_right x 0) hzx
  linarith

theorem read_upper_bracket (f : ℝ → ℝ) {m x e L : ℝ}
    (hm : 0≤ m) (he : 0≤ e) (hL : 0≤ L) (hx : x≤ m+e)
    (mono : MonotoneOn f (Set.Ici 0))
    (lip : |f (m+e)-f m|≤ L*|m+e-m|) :
    f (max x 0)≤ f m+L*e := by
  have htop : 0≤ m+e := add_nonneg hm he
  have herr : |m+e-m|≤ e := by
    rw [show m+e-m=e by ring,abs_of_nonneg he]
  have hh := (abs_le.mp (lip.trans
    (mul_le_mul_of_nonneg_left herr hL))).2
  have hmon := mono (le_max_right x 0) htop (max_le hx htop)
  linarith

end MindFormal.A641Awareness

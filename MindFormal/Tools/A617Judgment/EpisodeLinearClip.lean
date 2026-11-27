import Mathlib
set_option linter.style.header false

/-! A single linear threshold on a finite exponential-substitution
interval has one clipped active interval, including zero slope and empty
activity. The endpoints are calculated from one root and min/max. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set

structure LinearWindow (v m k : ℝ) where
  lo : ℝ
  hi : ℝ
  one_le_lo : 1 ≤ lo
  lo_le_hi : lo ≤ hi
  hi_le_v : hi ≤ v
  left : ∀ z ∈ Ioc 1 lo, m*z+k ≤ 0
  inside : ∀ z ∈ Ioc lo hi, 0 ≤ m*z+k
  right : ∀ z ∈ Ioc hi v, m*z+k ≤ 0

def clippedRoot (v r : ℝ) : ℝ := max 1 (min v r)

theorem clippedRoot_bounds {v r : ℝ} (hv : 1 ≤ v) :
    1 ≤ clippedRoot v r ∧ clippedRoot v r ≤ v :=
  ⟨le_max_left _ _,max_le hv (min_le_left _ _)⟩

theorem le_root_of_le_clip {v r z : ℝ} (hz : 1 < z)
    (hc : z ≤ clippedRoot v r) : z ≤ r := by
  rcases le_max_iff.mp hc with h | h
  · exact False.elim (not_le.mpr hz h)
  · exact h.trans (min_le_right _ _)

theorem root_le_of_clip_lt {v r z : ℝ} (hz : z ≤ v)
    (hc : clippedRoot v r < z) : r ≤ z := by
  have hm : min v r < z := lt_of_le_of_lt (le_max_right _ _) hc
  by_cases hr : r ≤ v
  · rw [min_eq_right hr] at hm
    exact hm.le
  · rw [min_eq_left (not_le.mp hr).le] at hm
    exact False.elim (not_lt.mpr hz hm)

def linearWindow (v m k : ℝ) (hv : 1 ≤ v) : LinearWindow v m k := by
  classical
  by_cases hm : 0 < m
  · let r := -k/m
    have he : m*r+k=0 := by dsimp [r]; field_simp [ne_of_gt hm]; ring
    have hb := clippedRoot_bounds (r := r) hv
    refine ⟨clippedRoot v r,v,hb.1,hb.2,le_rfl,?_,?_,?_⟩
    · intro z hz
      have hzr := le_root_of_le_clip hz.1 hz.2
      nlinarith
    · intro z hz
      have hrz := root_le_of_clip_lt hz.2 hz.1
      nlinarith
    · intro z hz
      exact False.elim (not_lt.mpr hz.2 hz.1)
  · by_cases hn : m < 0
    · let r := -k/m
      have he : m*r+k=0 := by dsimp [r]; field_simp [ne_of_lt hn]; ring
      have hb := clippedRoot_bounds (r := r) hv
      refine ⟨1,clippedRoot v r,le_rfl,hb.1,hb.2,?_,?_,?_⟩
      · intro z hz
        exact False.elim (not_lt.mpr hz.2 hz.1)
      · intro z hz
        have hzr := le_root_of_le_clip hz.1 hz.2
        nlinarith
      · intro z hz
        have hrz := root_le_of_clip_lt hz.2 hz.1
        nlinarith
    · have hm0 : m=0 := by linarith
      by_cases hk : 0 < k
      · refine ⟨1,v,le_rfl,hv,le_rfl,?_,?_,?_⟩
        · intro z hz
          exact False.elim (not_lt.mpr hz.2 hz.1)
        · intro z hz
          simpa only [hm0,zero_mul,zero_add] using hk.le
        · intro z hz
          exact False.elim (not_lt.mpr hz.2 hz.1)
      · refine ⟨1,1,le_rfl,le_rfl,hv,?_,?_,?_⟩
        · intro z hz
          exact False.elim (not_lt.mpr hz.2 hz.1)
        · intro z hz
          exact False.elim (not_lt.mpr hz.2 hz.1)
        · intro z _
          simpa only [hm0,zero_mul,zero_add] using (not_lt.mp hk)

end
end MindFormal.A617Judgment.Episodes

import MindFormal.Tools.A641Practice.QueryFlow
import MindFormal.Tools.A641Practice.QueryNeed

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section

def queryLimit (L z g J w : ℝ) : ℝ :=
  queryOutcome (L+J*z) (J*w) g (queryCueRoot (L+J*z) (J*w) g z)

theorem query_limit_impossible {L z g α J w : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hg : 0 ≤ g) (hα : 0 < α) (hθ : g+α < 1) (hJ : 0 < J) (hw : 0 ≤ w)
    (hp : g*(L+J*z) < z) (hB : (1-(g+α))*z-g*(L+J*z) ≤ 0) :
    queryLimit L z g J w < α := by
  have hU : 0 < L+J*z := by positivity
  have ha : 0 ≤ J*w := mul_nonneg hJ.le hw
  have hr := query_cue_root hU ha hg hp
  have hn := query_raw_nonnegative hU ha hg hp
  have he := (query_raw_fixed hU ha hg hp).1
  dsimp only [queryLimit,queryOutcome]
  rw [hr.2.1]
  exact (query_failure_test hU ha hg hz.le hα hθ hn he).mpr
    (query_need_impossible hL hz (by linarith) hθ hJ hB)

theorem query_limit_tests {L z g α J w : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hg : 0 ≤ g) (hα : 0 < α) (hθ : g+α < 1) (hJ : 0 < J) (hw : 0 ≤ w)
    (hB : 0 < (1-(g+α))*z-g*(L+J*z)) :
    (α < queryLimit L z g J w ↔ queryRequirement L z g (g+α) J < w) ∧
    (queryLimit L z g J w < α ↔ w < queryRequirement L z g (g+α) J) := by
  have hU : 0 < L+J*z := by positivity
  have ha : 0 ≤ J*w := mul_nonneg hJ.le hw
  have hp : g*(L+J*z) < z := by nlinarith [mul_pos (show 0 < g+α by linarith) hz]
  have hr := query_cue_root hU ha hg hp
  have hn := query_raw_nonnegative hU ha hg hp
  have he := (query_raw_fixed hU ha hg hp).1
  have hneed := query_need_positive_branch (w := w) hL hz hθ hJ hB
  dsimp only [queryLimit,queryOutcome]
  rw [hr.2.1]
  exact ⟨(query_support_test hU ha hg hz.le hα hθ hn he).trans hneed.1,
    (query_failure_test hU ha hg hz.le hα hθ hn he).trans hneed.2⟩

/-- Universal strict subset inequalities are the finite minimum window,
including K=1, where there is no nonempty proper subset. -/
theorem query_selectivity_window {L z g α w : ℝ} {K : ℕ}
    (hL : 0 < L) (hz : 0 < z) (hg : 0 ≤ g) (hα : 0 < α) (hθ : g+α < 1)
    (hK : 1 ≤ K) (hw : 0 ≤ w) (hB : 0 < (1-(g+α))*z-g*(L+(K:ℝ)*z)) :
    (α < queryLimit L z g K w ∧
      ∀ J : ℕ, 1 ≤ J → J < K → queryLimit L z g J w < α) ↔
    (queryRequirement L z g (g+α) K < w ∧
      ∀ J : ℕ, 1 ≤ J → J < K → w < queryRequirement L z g (g+α) J) := by
  have hKp : 0 < (K:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hK)
  have hfull := query_limit_tests hL hz hg hα hθ hKp hw hB
  have hsub (J : ℕ) (hJ : 1 ≤ J) (hJK : J < K) := by
    have hJp : 0 < (J:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hJ)
    have hJKr : (J:ℝ) ≤ K := by exact_mod_cast hJK.le
    have hBJ : 0 < (1-(g+α))*z-g*(L+(J:ℝ)*z) := by
      have hm := mul_nonneg (mul_nonneg hg hz.le) (sub_nonneg.mpr hJKr)
      nlinarith
    exact (query_limit_tests hL hz hg hα hθ hJp hw hBJ).2
  constructor
  · rintro ⟨h,hsubs⟩
    exact ⟨hfull.1.mp h,fun J hJ hJK ↦ (hsub J hJ hJK).mp (hsubs J hJ hJK)⟩
  · rintro ⟨h,hsubs⟩
    exact ⟨hfull.1.mpr h,fun J hJ hJK ↦ (hsub J hJ hJK).mpr (hsubs J hJ hJK)⟩

end
end MindFormal.A641Practice

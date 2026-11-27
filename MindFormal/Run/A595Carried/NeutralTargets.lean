import MindFormal.Run.A595Carried.NeutralWriteBounds
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open scoped BigOperators

def neutralInputs {N : ℕ} (u : Fin N → ℝ) (s : MindState (Fin N) 1 Unit Unit)
    (i : Fin N) : ℝ := max (u i+∑ l,mindRelation s i l*mindActivity s l) 0

theorem neutral_inputs_nonnegative {N : ℕ} (u : Fin N → ℝ)
    (s : MindState (Fin N) 1 Unit Unit) (i : Fin N) : 0 ≤ neutralInputs u s i :=
  le_max_right _ _

theorem neutral_inputs_perturb {N : ℕ} (u : Fin N → ℝ)
    (s : MindState (Fin N) 1 Unit Unit) {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, |mindActivity s i| ≤ 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ K) (i : Fin N) :
    |neutralInputs u s i-u i| ≤ N*K := by
  have hp := neutral_prediction_bound s hK (by norm_num : (0:ℝ) ≤ 1) hx hw i
  simp only [mul_one] at hp
  have h := abs_max_sub_max_le_abs
    (u i+∑ l,mindRelation s i l*mindActivity s l) (u i) 0
  rw [max_eq_left (hu i)] at h
  simp only [add_sub_cancel_left] at h
  exact h.trans hp

theorem neutral_target_perturb {N : ℕ} (u : Fin N → ℝ)
    (s : MindState (Fin N) 1 Unit Unit) {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, |mindActivity s i| ≤ 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ K) (i : Fin N) :
    |normalizedTarget 1 g (neutralInputs u s) i-normalizedTarget 1 0 u i| ≤ N^2*K+g := by
  have hh := normalizedTarget_lipschitz (g := g) (by norm_num : (0:ℝ)<1)
    (neutralInputs u s) u (neutral_inputs_nonnegative u s) hu i
  norm_num only [one_div,inv_one,one_mul] at hh
  have hs : (∑ l,|neutralInputs u s l-u l|) ≤ N^2*K := by
    calc
      _ ≤ ∑ _ : Fin N,(N:ℝ)*K := Finset.sum_le_sum fun l _ ↦
        neutral_inputs_perturb u s hK hu hx hw l
      _ = _ := by simp; ring
  have ht : |normalizedTarget 1 g u i-normalizedTarget 1 0 u i| ≤ g := by
    have h := abs_max_sub_max_le_abs (u i/pool 1 u-g) (u i/pool 1 u) 0
    simpa only [normalizedTarget,sub_zero,sub_sub_cancel_left,abs_neg,abs_of_nonneg hg] using h
  exact (abs_sub_le _ (normalizedTarget 1 g u i) _).trans
    ((add_le_add (hh.trans hs) ht).trans (by rfl))

/-- The omitted receiver has only a small numerator. Retaining that factor
in the denominator error is essential for the order-m-squared write margin. -/
theorem small_numerator_target {J p z g : ℝ} (hp : 1 ≤ p)
    (hz : 0 ≤ z) (hg : 0 ≤ g) :
    |max (J/p-g) 0-z/2| ≤ |J-z|+z*|p-2|/2+g := by
  have hpp : 0 < p := by linarith
  have he : J/p-z/2=((J-z)+(z/2)*(2-p))/p := by
    field_simp
    ring
  have hq : |J/p-z/2| ≤ |J-z|+z*|p-2|/2 := by
    rw [he,abs_div,abs_of_pos hpp]
    have ht := abs_add_le (J-z) ((z/2)*(2-p))
    rw [abs_mul,abs_of_nonneg (div_nonneg hz (by norm_num)),abs_sub_comm 2 p] at ht
    have hn : 0 ≤ |J-z|+z*|p-2|/2 := by positivity
    calc
      |(J-z)+(z/2)*(2-p)|/p ≤ (|J-z|+z*|p-2|/2)/p := by
        apply div_le_div_of_nonneg_right _ hpp.le
        nlinarith
      _ ≤ _ := div_le_self hn hp
  have hm := abs_max_sub_max_le_abs (J/p-g) (z/2) 0
  rw [max_eq_left (div_nonneg hz (by norm_num))] at hm
  have ht : |J/p-g-z/2| ≤ |J/p-z/2|+g := by
    have h := abs_sub (J/p-z/2) g
    rw [abs_of_nonneg hg] at h
    have he' : J/p-z/2-g=J/p-g-z/2 := by ring
    simpa only [he'] using h
  exact hm.trans (ht.trans (by linarith))

end
end MindFormal.A595Carried

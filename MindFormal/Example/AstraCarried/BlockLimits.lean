import MindFormal.Example.AstraCarried.HeldBank

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory Filter Topology
open scoped BigOperators
variable {N : ℕ}

/-- The full coholding limit retains the inactive row's orthogonal
component. It includes the prediction writer's removal of active
predictors from an inactive receiver. -/
def heldLimit (a : Fin N → ℝ) (W : RelationBank N) : RelationBank N := fun ij ↦
  if a ij.1 = 0 then
    W ij - (∑ l, a l * W (ij.1,l)) / (∑ l, a l ^ 2) * a ij.2
  else ((9 / 10 * a ij.1) / ((1 / 10) * ∑ l, a l ^ 2 + (9 / 10) * a ij.1)) * a ij.2

theorem heldBank_continuous_start (P : Parameters) (a : Fin N → ℝ) (t : ℝ) :
    Continuous (fun W ↦ heldBank P a W t) := by
  unfold heldBank coholdRow
  fun_prop

theorem exp_negative_rate {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(b*t))) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -b < 0 by linarith))
  simpa only [neg_mul,Function.comp_def,id_eq] using h

/-- Consecutive finite blocks can be chosen long enough without
resetting their entering bank. This limit permits that entering bank
itself to vary along a preceding finite-block limit. -/
theorem heldBank_limit (P : Parameters) (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha2 : 0 < ∑ i, a i ^ 2)
    {W : ℝ → RelationBank N} {V : RelationBank N}
    (hW : Tendsto W atTop (𝓝 V)) :
    Tendsto (fun t ↦ heldBank P a (W t) t) atTop (𝓝 (heldLimit a V)) := by
  apply tendsto_pi_nhds.mpr
  intro ij
  have hcoord (j : Fin N) := (tendsto_pi_nhds.mp hW) (ij.1,j)
  have hrow : Tendsto (fun t ↦ ∑ l, a l * W t (ij.1,l)) atTop
      (𝓝 (∑ l, a l * V (ij.1,l))) :=
    tendsto_finsetSum _ fun l _ ↦ (hcoord l).const_mul (a l)
  have hp := (hrow.div_const (∑ l, a l ^ 2)).mul_const (a ij.2)
  have hm : (0 : ℝ) < P.m := by exact_mod_cast P.m_pos
  have hd : 0 < (P.m : ℝ) * ((1 - 9 / 10) * ∑ l, a l ^ 2 + (9 / 10) * a ij.1) := by
    have := ha ij.1
    positivity
  have he2 := exp_negative_rate hd
  have hs := (((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1)).sub he2).mul_const
    (((1 - (9 / 10 : ℝ)) * 0 + 9 / 10 * a ij.1) /
      ((1 - 9 / 10) * ∑ l, a l ^ 2 + 9 / 10 * a ij.1))).mul_const (a ij.2)
  by_cases hi : a ij.1 = 0
  · have hh := (((hcoord ij.2).sub hp).add (he2.mul hp)).add hs
    simpa [heldBank,coholdRow,heldLimit,hi] using hh
  · have hia : 0 < a ij.1 := lt_of_le_of_ne (ha ij.1) (Ne.symm hi)
    have he1 := exp_negative_rate (show 0 < (P.m : ℝ) * (9 / 10) * a ij.1 by positivity)
    have hh := ((he1.mul ((hcoord ij.2).sub hp)).add (he2.mul hp)).add hs
    simpa [heldBank,coholdRow,heldLimit,hi,show (1 : ℝ)-9/10 = 1/10 by norm_num] using hh

end
end MindFormal.AstraCarried

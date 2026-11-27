import MindFormal.Example.PageReductions.FlatQuiet
import Mathlib.Topology.MetricSpace.Contracting
set_option linter.style.header false

/-! The old TR query's complete pool and its actual contraction constant. -/
namespace MindFormal.A617Judgment.VectorQuery
noncomputable section
open Set
open scoped NNReal BigOperators
variable {N : ℕ}

def raw (G : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  max (u i+∑ j, G i j*x j) 0

def field (σ g : ℝ) (G : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  normalizedTarget σ g (raw G u x)

def rate (N : ℕ) (σ M : ℝ) : ℝ := (N+1)*M/σ

theorem raw_lipschitz (G : Fin N → Fin N → ℝ) (u : Fin N → ℝ)
    {M : ℝ} (hrow : ∀ i, ∑ j, |G i j| ≤ M) (x y : Fin N → ℝ) (i : Fin N) :
    |raw G u x i-raw G u y i| ≤ M*‖x-y‖ := by
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc
    |∑ j, (G i j*x j-G i j*y j)| ≤ ∑ j, |G i j*x j-G i j*y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |G i j| * ‖x-y‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x-y) j)
        (abs_nonneg _)
    _ ≤ M*‖x-y‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _)

theorem field_lipschitz {σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (g : ℝ) (G : Fin N → Fin N → ℝ) (u : Fin N → ℝ)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (x y : Fin N → ℝ) :
    ‖field σ g G u x-field σ g G u y‖ ≤ rate N σ M*‖x-y‖ := by
  have hL : 0 ≤ rate N σ M := by unfold rate; positivity
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |normalizedTarget σ g (raw G u x) i-
    normalizedTarget σ g (raw G u y) i| ≤ _
  have hh := normalizedTarget_lipschitz (g := g) hσ (raw G u x) (raw G u y)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i
  have hs : ∑ j, |raw G u x j-raw G u y j| ≤ N*(M*‖x-y‖) := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ raw_lipschitz G u hrow x y j)
  refine hh.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  unfold rate
  have hm : 0 ≤ M*‖x-y‖/σ := by positivity
  convert (le_add_of_nonneg_right hm :
    (N:ℝ)*(M*‖x-y‖/σ) ≤ (N:ℝ)*(M*‖x-y‖/σ)+M*‖x-y‖/σ) using 1 <;> ring

theorem contract {σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (g : ℝ) (G : Fin N → Fin N → ℝ) (u : Fin N → ℝ)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1) :
    ContractingWith ⟨rate N σ M, by unfold rate; positivity⟩ (field σ g G u) := by
  refine ⟨hL, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (field σ g G u x) (field σ g G u y) ≤ rate N σ M*dist x y
  simpa only [dist_eq_norm] using field_lipschitz hσ hM g G u hrow x y

theorem field_bounds {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1)
    (G : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    0 ≤ field σ g G u x i ∧ field σ g G u x i ≤ 1-g := by
  have hb := normalizedTarget_bounds σ g (raw G u x) i hσ hg hg1
    (fun _ ↦ le_max_right _ _)
  exact ⟨hb.1, hb.2.le⟩

/-- The source's frozen comparison is constructed by contraction, with the
full self-including pool and every entry of the computed reference matrix. -/
theorem fixed_point {σ g M : ℝ} (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1)
    (hM : 0 ≤ M) (G : Fin N → Fin N → ℝ) (u : Fin N → ℝ)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1) :
    ∃ x : Fin N → ℝ, field σ g G u x = x ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 1-g) ∧
      (∀ y, field σ g G u y = y → y = x) ∧
      ‖x-field σ g G u (field σ g G u 0)‖ ≤ (rate N σ M)^2/(1-rate N σ M) := by
  have hc := contract hσ hM g G u hrow hL
  let x := hc.fixedPoint (field σ g G u)
  have hx : field σ g G u x = x := hc.fixedPoint_isFixedPt
  refine ⟨x, hx, ?_, fun y hy ↦ hc.fixedPoint_unique hy, ?_⟩
  · intro i
    rw [← hx]
    exact field_bounds hσ hg hg1 G u x i
  · have hn : ‖field σ g G u (0 : Fin N → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (field_bounds hσ hg hg1 G u 0 i).1]
      exact (field_bounds hσ hg hg1 G u 0 i).2.trans (by linarith)
    have he := hc.apriori_dist_iterate_fixedPoint_le (0 : Fin N → ℝ) 2
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      dist_eq_norm, zero_sub, norm_neg] at he
    change ‖field σ g G u (field σ g G u 0)-x‖ ≤
      ‖field σ g G u 0‖*(rate N σ M)^2/(1-rate N σ M) at he
    rw [norm_sub_rev]
    apply he.trans
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (rate N σ M)]) (by linarith)

end
end MindFormal.A617Judgment.VectorQuery

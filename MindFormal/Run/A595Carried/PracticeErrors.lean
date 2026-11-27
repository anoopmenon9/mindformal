import MindFormal.Tools.A595Carried.OmissionFilters
import MindFormal.Run.A595Carried.NeutralTargets

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped BigOperators

theorem conv_mixed_error {x xb d e c G t : ℝ} {T Tb φ : ℝ → ℝ}
    (ht : 0 ≤ t) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hT : IntervalIntegrable T volume 0 t) (hTb : IntervalIntegrable Tb volume 0 t)
    (hφ : IntervalIntegrable φ volume 0 t) (hφ0 : ∀ s ∈ Icc 0 t, 0 ≤ φ s)
    (hx : |x - xb| ≤ d) (hf : ∀ s ∈ Icc 0 t, |T s - Tb s| ≤ e + c * φ s)
    (hG : (∫ s in (0 : ℝ)..t, φ s) ≤ G) :
    |expConv 1 x T t-expConv 1 xb Tb t| ≤ d+e+c*G := by
  have hh := expConv_sub_le (by norm_num : (0:ℝ)<1) ht hT hTb hx
  have hw := expConv_weighted_le (ν := 1) (Ca := 0) (Cb := 0) (C0 := e)
    (Cφ := c) (Δa := 0) (Δb := 0) (a := fun _ ↦ 0) (b := fun _ ↦ 0)
    (H := t) (f := fun s ↦ T s-Tb s) (φ := φ)
    (by norm_num) ht le_rfl le_rfl le_rfl he hc (hT.sub hTb)
    intervalIntegrable_const intervalIntegrable_const hφ hφ0
    (by intro s hs; simpa only [zero_mul,zero_add] using hf s hs)
    (by simp) (by simp)
  simp only [one_mul,neg_one_mul,zero_mul,zero_add] at hh hw
  have hg := mul_le_mul_of_nonneg_left hG hc
  nlinarith [mul_nonneg he (Real.exp_pos (-t)).le]

theorem neutral_pool_perturb {N : ℕ} (u : Fin N → ℝ)
    (s : MindState (Fin N) 1 Unit Unit) {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, |mindActivity s i| ≤ 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ K) :
    |pool 1 (neutralInputs u s)-pool 1 u| ≤ N^2*K := by
  simp only [pool,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin N,(N:ℝ)*K := Finset.sum_le_sum fun j _ ↦
      neutral_inputs_perturb u s hK hu hx hw j
    _ = _ := by simp; ring

theorem two_cue_baseline (u : Fin 2 → ℝ) (hu : 0 ≤ u 0) (hu1 : u 0 ≤ 1) (hz : u 1 = 0) :
    |normalizedTarget 1 0 u 0-1/2| ≤ 1-u 0 ∧ pool 1 u=1+u 0 := by
  have hp : 0 < 1+u 0 := by linarith
  have hq : 0 ≤ u 0/(1+u 0) := div_nonneg hu hp.le
  have hle : u 0/(1+u 0) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hn : 1/2-u 0/(1+u 0) ≤ 1-u 0 := by
    have hh : u 0-1/2 ≤ u 0/(1+u 0) := (le_div_iff₀ hp).mpr (by
      nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)])
    linarith
  have hpool : pool 1 u=1+u 0 := by simp [pool,Fin.sum_univ_two,hz]
  refine ⟨?_,hpool⟩
  simp only [normalizedTarget,hpool,sub_zero,max_eq_left hq,
    abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

end
end MindFormal.A595Carried

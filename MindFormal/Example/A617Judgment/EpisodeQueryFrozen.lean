import MindFormal.Example.A617Judgment.EpisodeQueryApproximation
import MindFormal.Example.PageReductions.QueryMargin
set_option linter.style.header false

/-! N4's signed full-pool comparison is constructed, and its second
convolution iterate has the printed finite-horizon error. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped NNReal BigOperators
variable {N : ℕ}

def firstQuery (ν a : ℝ) (e : Fin N) (t : ℝ) : Fin N → ℝ :=
  fun i ↦ if i=e then a*firstTail ν t else 0

def secondQuery (ν σ g : ℝ) (G : Fin N → Fin N → ℝ) (e : Fin N)
    (t : ℝ) : Fin N → ℝ :=
  fun i ↦ expConv ν 0 (fun s ↦ field σ g G e (firstQuery ν (1 / 2 - g) e s) i) t

theorem firstQuery_eq (ν : ℝ) {σ g : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 ≤ g) (ha : 0 ≤ 1 / 2 - g) (G : Fin N → Fin N → ℝ) (e : Fin N)
    (t : ℝ) :
    firstQuery ν (1 / 2 - g) e t = fun i ↦ expConv ν 0 (fun _ ↦ field σ g G e 0 i) t := by
  rw [field_zero hσ hg]
  funext i
  by_cases hi : i=e
  · simp only [firstQuery,hi,ite_true,max_eq_left ha,expConv_eq,mul_zero,zero_add,
      intervalIntegral.integral_mul_const,← mul_assoc,expKernel_integral hν t,firstTail]
    ring
  · simp [firstQuery,hi,expConv]

theorem field_zero_size {σ g : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) (ha : 0 ≤ 1 / 2 - g)
    (G : Fin N → Fin N → ℝ) (e : Fin N) : ‖field σ g G e 0‖ ≤ 1 / 2 - g := by
  rw [field_zero hσ hg]
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro i
  by_cases hi : i=e
  · simp only [hi,ite_true,Real.norm_eq_abs,max_eq_left ha,abs_of_nonneg ha,le_refl]
  · simp only [hi,ite_false,norm_zero]
    exact ha

theorem frozen_second_enclosure {ν σ g M : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 < g) (hga : g < 1 / 2) (hM : 0 ≤ M) (H : ℝ≥0)
    (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1) :
    ∃ x : C(ℝ, Fin N → ℝ),
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        x t i = expConv ν 0 (fun s ↦ field σ g G e (x s) i) t) ∧
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1-g) ∧ x 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) H,
        ‖x t-secondQuery ν σ g G e t‖ ≤
          (1 / 2 - g)*(rate N σ M)^2/(1-rate N σ M)*thirdTail ν t) := by
  have hg1 : g < 1 := by linarith
  have ha : 0 ≤ 1 / 2 - g := by linarith
  have hL0 : 0 ≤ rate N σ M := by unfold rate; positivity
  obtain ⟨x,hx,hb,hz⟩ := frozen_trajectory hν hσ hg hg1 hM H G e hrow hL
  have hF := (contract hσ hM g G e hrow hL).2.continuous
  have he := volterra_second_error hν H.coe_nonneg hL0 hL ha (field σ g G e)
    hF (field_zero_size hσ hg.le ha G e) (field_lipschitz hσ hM g G e hrow) x hx
  refine ⟨x,hx,hb,hz,?_⟩
  intro t ht
  have hy : secondQuery ν σ g G e t = fun i ↦ expConv ν 0
      (fun s ↦ field σ g G e (fun j ↦ expConv ν 0 (fun _ ↦ field σ g G e 0 j) s) i) t := by
    funext i
    unfold secondQuery
    congr 1
    funext s
    rw [firstQuery_eq ν hν hσ hg.le ha G e s]
  rw [hy]
  exact he t ht

theorem frozen_rest_enclosure {σ g M : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (hga : g < 1 / 2) (hM : 0 ≤ M) (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1) :
    ∃ x : Fin N → ℝ, field σ g G e x=x ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 1-g) ∧
      (∀ y, field σ g G e y=y → y=x) ∧
      ‖x-field σ g G e (field σ g G e 0)‖ ≤
        (1 / 2 - g)*(rate N σ M)^2/(1-rate N σ M) := by
  have hc := contract hσ hM g G e hrow hL
  let x := hc.fixedPoint (field σ g G e)
  have hx : field σ g G e x=x := hc.fixedPoint_isFixedPt
  refine ⟨x,hx,fun i ↦ ?_,fun y hy ↦ hc.fixedPoint_unique hy,?_⟩
  · rw [← hx]
    exact field_bounds hσ hg (by linarith) G e x i
  · have ha : 0 ≤ 1 / 2 - g := by linarith
    have hn := field_zero_size hσ hg.le ha G e
    have he := hc.apriori_dist_iterate_fixedPoint_le (0 : Fin N → ℝ) 2
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,dist_eq_norm,
      zero_sub,norm_neg] at he
    rw [norm_sub_rev]
    exact he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) (sub_pos.mpr hL).le)

end
end MindFormal.A617Judgment.EpisodeFamily

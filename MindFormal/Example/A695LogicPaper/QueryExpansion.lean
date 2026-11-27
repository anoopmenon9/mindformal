import MindFormal.Example.A695LogicPaper.QueryCutoff
import MindFormal.Tools.A695LogicPaper.ShortQueryShare

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.ShortQuery
noncomputable section
open Set MeasureTheory A617Judgment.Episodes A617Judgment.EpisodeFamily
open PageReductions.Query
open scoped NNReal
variable {N : ℕ}

theorem second_zero_remainder {σ M t : ℝ}
    (hσ : 0 < σ) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (G : Fin N → Fin N → ℝ) (e i : Fin N) (hie : i ≠ e)
    (hrow : ∀ i,∑ j,|G i j| ≤ M) (hpos : 0 ≤ G e e)
    (hself : (1/2:ℝ)*|G e e| < σ) :
    |secondQuery 1 σ 0 G e t i-queryC (1/2) G e i/(2*σ)*secondTail 1 t| ≤
      queryC (1/2) G e i*queryB (1/2) G e/(2*σ)^2*t*secondTail 1 t := by
  let B := queryB (1/2) G e
  let C := queryC (1/2) G e i
  have hB : 0 ≤ B := by
    dsimp [B,queryB]
    exact mul_nonneg (by norm_num)
      (add_nonneg hpos (Finset.sum_nonneg fun j _ ↦ le_max_right _ _))
  have hC : 0 ≤ C := by dsimp [C,queryC]; positivity
  have hf : Continuous (fun s ↦ field σ 0 G e (firstQuery 1 (1/2-0) e s) i) :=
    (continuous_apply i).comp ((field_continuous hσ hM 0 G e hrow).comp
      (first_continuous 1 (1/2-0) e))
  have hg : Continuous (fun s ↦ C/(2*σ)*firstTail 1 s) := by unfold firstTail; fun_prop
  have hE : Continuous (fun s ↦ (C*B/(2*σ)^2*t)*firstTail 1 s) := by
    unfold firstTail
    fun_prop
  have he (s : ℝ) (hs : s ∈ Icc 0 t) :
      |field σ 0 G e (firstQuery 1 (1/2-0) e s) i-C/(2*σ)*firstTail 1 s| ≤
        (C*B/(2*σ)^2*t)*firstTail 1 s := by
    rw [field_firstQuery (by norm_num) (by norm_num) hs.1 G e i hie
      (by simpa using hself),sub_zero]
    simp only [sub_zero]
    have hp : 0 ≤ queryShare 1 (2*σ) B C s := by
      rw [queryShare_filter_form]
      exact div_nonneg (mul_nonneg hC (firstTail_nonneg (by norm_num) hs.1))
        (add_nonneg (by positivity)
          (mul_nonneg hB (firstTail_nonneg (by norm_num) hs.1)))
    change |max (queryShare 1 (2*σ) B C s) 0-C/(2*σ)*firstTail 1 s| ≤ _
    rw [max_eq_left hp]
    exact share_remainder (by positivity) hB hC hs.1 hs.2
  have hh := convolution_error_envelope (by norm_num : (0:ℝ) < 1) ht _ _ _
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (hE.intervalIntegrable _ _) he
  simpa only [expConv_zero_mul,expConv_firstTail,secondQuery] using hh

/-- The full finite-query expansion retains the positive cutoff, the entire
pool denominator, and the third-iterate remainder. -/
theorem frozen_expansion {σ g M : ℝ}
    (hσ : 0 < σ) (hg : 0 < g) (hga : g < 1/2) (hM : 0 ≤ M)
    (H : ℝ≥0) (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i,∑ j,|G i j| ≤ M) (hL : rate N σ M < 1)
    (hpos : ∀ i j,0 ≤ G i j) (hself : (1/2:ℝ)*|G e e| < σ) :
    ∃ x : C(ℝ,Fin N → ℝ),
      (∀ t ∈ Icc (0:ℝ) H,∀ i,
        x t i=expConv 1 0 (fun s ↦ field σ g G e (x s) i) t) ∧
      (∀ t ∈ Icc (0:ℝ) H,∀ i,0 ≤ x t i ∧ x t i ≤ 1-g) ∧ x 0=0 ∧
      ∀ t ∈ Icc (0:ℝ) H,∀ i,i ≠ e →
        |x t i-G i e/(8*σ)*t^2| ≤
          (1/2-g)*(rate N σ M)^2/(1-rate N σ M)*thirdTail 1 t+
          (1+rate N σ M)*g+
          queryC (1/2) G e i*queryB (1/2) G e/(2*σ)^2*t*secondTail 1 t+
          G i e/(4*σ)*|secondTail 1 t-t^2/2| := by
  obtain ⟨x,hx,hxb,hx0,herr⟩ := frozen_second_enclosure
    (by norm_num : (0:ℝ) < 1) hσ hg hga hM H
    G e hrow hL
  refine ⟨x,hx,hxb,hx0,?_⟩
  intro t ht i hie
  have h1 := (norm_le_pi_norm (x t-secondQuery 1 σ g G e t) i).trans (herr t ht)
  have h2 := second_cutoff_error (by norm_num : (0:ℝ) < 1) hσ hg.le hM ht.1 G e hrow i
  have h3 := second_zero_remainder hσ hM ht.1 G e i hie hrow (hpos e e) hself
  have hc : queryC (1/2) G e i/(2*σ)=G i e/(4*σ) := by
    rw [queryC,max_eq_left (hpos i e)]
    ring
  rw [hc] at h3
  have h4 : |G i e/(4*σ)*secondTail 1 t-G i e/(8*σ)*t^2| =
      G i e/(4*σ)*|secondTail 1 t-t^2/2| := by
    rw [show G i e/(4*σ)*secondTail 1 t-G i e/(8*σ)*t^2=
      G i e/(4*σ)*(secondTail 1 t-t^2/2) by ring,abs_mul,
      abs_of_nonneg (div_nonneg (hpos i e) (by positivity))]
  have ht1 := abs_sub_le (x t i) (secondQuery 1 σ g G e t i)
    (secondQuery 1 σ 0 G e t i)
  have ht2 := abs_sub_le (x t i) (secondQuery 1 σ 0 G e t i)
    (G i e/(4*σ)*secondTail 1 t)
  have ht3 := abs_sub_le (x t i) (G i e/(4*σ)*secondTail 1 t)
    (G i e/(8*σ)*t^2)
  simp only [Real.norm_eq_abs,Pi.sub_apply] at h1
  linarith

end
end MindFormal.A695LogicPaper.ShortQuery

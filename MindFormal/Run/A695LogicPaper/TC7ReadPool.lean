import MindFormal.Run.A695LogicPaper.TC7QuenchTarget

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set
open scoped BigOperators

/-- The same calibrated three-content read distinguishes the retained
cue gains. Inactive inputs are genuinely zero in this full pool, rather
than removed from the normalization after it is evaluated. -/
theorem retained_read_pool (continued : Bool) (J : Fin 6 → ℝ)
    {D R x : ℝ} (hD : D∈Ioc (0 : ℝ) 1) (hR : R∈Icc (0 : ℝ) (D/10))
    (hx : x∈Icc (1/2 : ℝ) 2) (hJ : ∀ i,0 ≤ J i)
    (hzero : ∀ i : Fin 6,3 ≤ i.val → J i=0)
    (h0 : |J 0-(16/7+(if continued then 1 else -1)*D*x/2)| ≤ D/10000)
    (h1 : |J 1-(16/7+(if continued then 1 else -1)*R*x/2)| ≤ D/10000)
    (h2 : |J 2-61/7| ≤ D/10000) :
    if continued then
      3/20+D/10000 ≤ normalizedTarget 1 (1/100) J 0 ∧
      normalizedTarget 1 (1/100) J 1 ≤ 3/20-D/10000
    else
      3/20+D/10000 ≤ normalizedTarget 1 (1/100) J 1 ∧
      normalizedTarget 1 (1/100) J 0 ≤ 3/20-D/10000 := by
  have hP := pool_pos 1 J (by norm_num) hJ
  have heq : pool 1 J=1+J 0+J 1+J 2 := by
    have h3 := hzero 3 (by decide)
    have h4 := hzero 4 (by decide)
    have h5 := hzero 5 (by decide)
    norm_num [pool,Fin.sum_univ_succ,h3,h4,h5]
    ring
  have hDxlo := mul_le_mul_of_nonneg_left hx.1 hD.1.le
  have hDxhi := mul_le_mul_of_nonneg_left hx.2 hD.1.le
  have hRx := mul_le_mul_of_nonneg_right hR.2 (show 0 ≤ x by linarith [hx.1])
  have hR0 := mul_nonneg hR.1 (show 0 ≤ x by linarith [hx.1])
  have hthreshold : 0 ≤ (3/20 : ℝ)-D/10000 := by linarith [hD.2]
  have h0lo := (abs_le.mp h0).1
  have h0hi := (abs_le.mp h0).2
  have h1lo := (abs_le.mp h1).1
  have h1hi := (abs_le.mp h1).2
  have h2lo := (abs_le.mp h2).1
  have h2hi := (abs_le.mp h2).2
  have lower (i : Fin 6)
      (h : (16/100+D/10000)*pool 1 J ≤ J i) :
      3/20+D/10000 ≤ normalizedTarget 1 (1/100) J i := by
    apply le_max_of_le_left
    have hd := (le_div_iff₀ hP).mpr h
    linarith
  have upper (i : Fin 6)
      (h : J i ≤ (16/100-D/10000)*pool 1 J) :
      normalizedTarget 1 (1/100) J i ≤ 3/20-D/10000 := by
    apply max_le _ hthreshold
    have hd := (div_le_iff₀ hP).mpr h
    linarith
  cases continued
  · simp only [Bool.false_eq_true,ite_false] at h0lo h0hi h1lo h1hi ⊢
    have hPu : pool 1 J ≤ 20 := by rw [heq]; nlinarith [hD.2]
    have hcost := mul_le_mul_of_nonneg_left hPu (by positivity [hD.1] : 0 ≤ D/10000)
    constructor
    · apply lower
      rw [heq] at hcost ⊢
      nlinarith
    · apply upper
      rw [heq] at hcost ⊢
      nlinarith
  · simp only [ite_true] at h0lo h0hi h1lo h1hi ⊢
    have hPu : pool 1 J ≤ 20 := by rw [heq]; nlinarith [hD.2]
    have hcost := mul_le_mul_of_nonneg_left hPu (by positivity [hD.1] : 0 ≤ D/10000)
    constructor
    · apply lower
      rw [heq] at hcost ⊢
      nlinarith
    · apply upper
      rw [heq] at hcost ⊢
      nlinarith

end
end MindFormal.A695LogicPaper.TC7

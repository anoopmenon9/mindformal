import MindFormal.Tools.CountableScopeRepair.Tail

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open CountableScopeRepair

def activityVariance (σ ν H : ℝ) : ℝ := σ^2*(Real.exp (2*ν*H)-1)/(2*ν)

/-- AS1.10's integrating-factor variance dominates the original-row
variance; the raw-innovation reflected corridor therefore has at most its
printed failure price, including zero loadings. -/
theorem enclosure_price_le {ε σ ν H : ℝ} (hν : 0 < ν) (hH : 0 < H) :
    rowPrice (ε/2) (σ^2*H) ≤ 2*Real.exp (-ε^2/(8*activityVariance σ ν H)) := by
  have hv : σ^2*H ≤ activityVariance σ ν H := by
    unfold activityVariance
    apply (le_div_iff₀ (by positivity : 0 < 2*ν)).mpr
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*ν*H)) (sq_nonneg σ)
    nlinarith
  by_cases hz : σ^2*H=0
  · simp only [rowPrice,hz,ite_true]
    positivity
  · have hc : 0 < σ^2*H := lt_of_le_of_ne (mul_nonneg (sq_nonneg _) hH.le) (Ne.symm hz)
    have hV : 0 < activityVariance σ ν H := hc.trans_le hv
    rw [rowPrice,ite_eq_right hz]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply Real.exp_le_exp.mpr
    have he : -(ε/2)^2/(2*(σ^2*H)) = -ε^2/(8*(σ^2*H)) := by ring
    rw [he]
    have hh := div_le_div_of_nonneg_left (sq_nonneg ε)
      (show 0 < 8*(σ^2*H) by positivity) (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 8))
    simpa only [neg_div] using neg_le_neg hh

/-- Larger allowances worsen the *corridor*: the inner set can shrink
and the outer set can grow. This is a deterministic set statement, with
no assertion about the actual membership probability. -/
theorem allowance_sets {I : Type*} (lo hi ε δ : I → ℝ) (bar : ℝ)
    (hεδ : ∀ i,ε i ≤ δ i) :
    {i | bar+δ i ≤ lo i} ⊆ {i | bar+ε i ≤ lo i} ∧
    {i | bar-ε i ≤ hi i} ⊆ {i | bar-δ i ≤ hi i} := by
  constructor
  · intro i hi'
    change bar+δ i ≤ lo i at hi'
    change bar+ε i ≤ lo i
    linarith [hεδ i]
  · intro i hi'
    change bar-ε i ≤ hi i at hi'
    change bar-δ i ≤ hi i
    linarith [hεδ i]

end
end MindFormal.A641Awareness

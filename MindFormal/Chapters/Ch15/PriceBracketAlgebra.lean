import MindFormal.Chapters.Ch15.NormalQuantile
import MindFormal.Chapters.Ch15.ReadBills
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Transactions
noncomputable section
open Set

/-- L55: a response probability above one half bounds the price on one side.
The other endpoint of a grid bracket need not have probability exactly one half. -/
theorem half_price_upper {p p0 intercept slope spread error epsilon actual : ℝ}
    (hs : 0 < slope) (hv : 0 < spread) (he : 0 ≤ epsilon) (hh : epsilon < 1/2)
    (upper : actual ≤ normalCDF ((intercept-slope*(p-p0)+error)/spread)+epsilon)
    (side : 1/2 ≤ actual) :
    p-affinePriceZero p0 intercept slope ≤
      (error+spread*normalQuantile (1/2+epsilon))/slope := by
  have hq := normal_quantile_spec (p := 1/2+epsilon) (by constructor <;> linarith)
  have hn := normalCDF_neg (normalQuantile (1/2+epsilon))
  rw [hq] at hn
  have h : -normalQuantile (1/2+epsilon) ≤
      (intercept-slope*(p-p0)+error)/spread := by
    apply normalCDF_strictMono.le_iff_le.mp
    rw [hn]
    linarith
  rw [le_div_iff₀ hv] at h
  rw [le_div_iff₀ hs]
  unfold affinePriceZero
  have hc := div_mul_cancel₀ intercept hs.ne'
  nlinarith

/-- L55: the below-half endpoint gives the complementary price bound.
Only the original Gaussian probability enclosure and its source side are used. -/
theorem half_price_lower {p p0 intercept slope spread error epsilon actual : ℝ}
    (hs : 0 < slope) (hv : 0 < spread) (he : 0 ≤ epsilon) (hh : epsilon < 1/2)
    (lower : normalCDF ((intercept-slope*(p-p0)-error)/spread)-epsilon ≤ actual)
    (side : actual ≤ 1/2) :
    affinePriceZero p0 intercept slope-p ≤
      (error+spread*normalQuantile (1/2+epsilon))/slope := by
  have hq := normal_quantile_spec (p := 1/2+epsilon) (by constructor <;> linarith)
  have h : (intercept-slope*(p-p0)-error)/spread ≤
      normalQuantile (1/2+epsilon) := by
    apply normalCDF_strictMono.le_iff_le.mp
    rw [hq]
    linarith
  rw [div_le_iff₀ hv] at h
  rw [le_div_iff₀ hs]
  unfold affinePriceZero
  have hc := div_mul_cancel₀ intercept hs.ne'
  nlinarith

/-- L55: an actual finite bracket bounds every reported price in it.
Both native endpoint errors and the genuine endpoint spacing are retained. -/
theorem price_bracket_error {left right reported center rleft rright : ℝ}
    (hl : left-center ≤ rleft) (hr : center-right ≤ rright)
    (reported_mem : reported ∈ Icc left right) :
    |reported-center| ≤ max rleft rright+(right-left) := by
  rw [abs_le]
  constructor <;> linarith [le_max_left rleft rright,le_max_right rleft rright,
    reported_mem.1,reported_mem.2]

end
end MindFormal.Transactions

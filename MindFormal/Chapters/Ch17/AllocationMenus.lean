import MindFormal.Tools.QuantalIdentification
import MindFormal.Chapters.Ch10.ResponseAlgebra
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.AllocationMenus
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {A : Type*}

/-- The reference menu optimum is a consequence of the complete affine
advantage margins. Neither a reference nor a native maximizer is supplied. -/
theorem margin_optimal (support utility price : A → ℝ) (scale valueError : ℝ) (w : A)
    (hv : 0 ≤ valueError) (hp : ∀ a, 0 ≤ price a)
    (advantage : ∀ a, a ≠ w →
      support a-support w+2*valueError+price a < scale*(utility w-utility a)) :
    ∀ a, support a+scale*utility a ≤ support w+scale*utility w := by
  intro a
  by_cases h : a = w
  · subst a; exact le_rfl
  · have := advantage a h
    linarith [hp a]

/-- The full rejection penalty decreases with a share when the acquired
acceptance forecast increases. Every monetary factor is retained. -/
theorem rejection_penalty {scale low high acceptLow acceptHigh : ℝ}
    (hs : 0 ≤ scale) (hlo : low ≤ high) (hhi : high ≤ 1)
    (hp0 : 0 ≤ 1-acceptHigh) (hp : acceptLow ≤ acceptHigh) :
    scale*(1-high)*(1-acceptHigh) ≤ scale*(1-low)*(1-acceptLow) := by
  have h1 : (1-high)*(1-acceptHigh) ≤ (1-low)*(1-acceptLow) :=
    mul_le_mul (by linarith) (by linarith) hp0 (by linarith)
  nlinarith

/-- Subtracting a nonincreasing rejection loss cannot move a strict dictator
winner down the ordered share menu. These are the source's comparison scores. -/
theorem veto_order (share score penalty : A → ℝ) (d u : A)
    (hd : ∀ z, z ≠ d → score z < score d)
    (hu : ∀ z, score z - penalty z ≤ score u - penalty u)
    (hp : ∀ z w, share z < share w → penalty w ≤ penalty z) :
    share d ≤ share u := by
  by_contra h
  have hlt : share u < share d := lt_of_not_ge h
  have hne : u ≠ d := by intro h; subst u; exact lt_irrefl _ hlt
  have h1 := hd u hne
  have h2 := hu d
  have h3 := hp u d hlt
  linarith

/-- The source's strict switch test excludes the former winner. -/
theorem veto_switch (score penalty : A → ℝ) (d u z : A)
    (hu : ∀ a, score a - penalty a ≤ score u - penalty u)
    (crossing : penalty d - penalty z > score d - score z) : u ≠ d := by
  intro h
  subst u
  have := hu z
  linarith

/-- Giving support exceeding the foregone monetary read excludes zero from
the complete dictator menu; a zero-valued response is not assumed. -/
theorem positive_gift (share support : A → ℝ) (scale : ℝ) (zero z d : A)
    (hzero : share zero = 0) (hnonneg : ∀ a, 0 ≤ share a)
    (hzeros : ∀ a, share a = 0 → a = zero)
    (support_margin : scale * share z < support z - support zero)
    (hd : ∀ a, scale * (1-share a) + support a ≤
      scale * (1-share d) + support d) : 0 < share d := by
  by_contra h
  have hz : share d = 0 := le_antisymm (le_of_not_gt h) (hnonneg d)
  have he := hzeros d hz
  subst d
  have := hd z
  rw [hzero] at this
  linarith

/-- The near-half location test excludes every other finite offer. -/
theorem located_offer (share support acceptance : A → ℝ) {scale : ℝ}
    (hs : 0 < scale) (center : A)
    (injective : Function.Injective share)
    (flat : ∀ z, share center < share z → acceptance z = acceptance center)
    (positive : 0 < acceptance center)
    (support_above : ∀ z, share center < share z → support z ≤ support center)
    (below : ∀ z, share z < share center →
      support z - support center < scale *
        ((1-share center)*acceptance center - (1-share z)*acceptance z)) :
    ∀ z, z ≠ center →
      scale*(1-share z)*acceptance z + support z <
        scale*(1-share center)*acceptance center + support center := by
  intro z hne
  rcases lt_trichotomy (share z) (share center) with h | h | h
  · have := below z h
    nlinarith
  · exact (hne (injective h)).elim
  · rw [flat z h]
    have := support_above z h
    have hp := mul_pos hs positive
    nlinarith

/-- Two full-menu winner inequalities give the private-cost comparative
static without a best-response instruction in the native equations. -/
theorem cost_order (share support : A → ℝ) {d₀ d₁ : ℝ} (rise : d₀ < d₁)
    (early late : A)
    (he : ∀ z, support z - d₀ * share z ≤ support early - d₀ * share early)
    (hl : ∀ z, support z - d₁ * share z ≤ support late - d₁ * share late) :
    share late ≤ share early := by
  have h1 := he late
  have h2 := hl early
  nlinarith

/-- Increasing the weight of a strictly increasing retained-bank bonus
cannot move the chosen contribution downward. -/
theorem bonus_order (share base bonus : A → ℝ) {α₀ α₁ : ℝ} (rise : α₀ < α₁)
    (ordered : ∀ a b, share a < share b → bonus a < bonus b)
    (early late : A)
    (he : ∀ z, base z + α₀*bonus z ≤ base early + α₀*bonus early)
    (hl : ∀ z, base z + α₁*bonus z ≤ base late + α₁*bonus late) :
    share early ≤ share late := by
  by_contra h
  have hb := ordered late early (lt_of_not_ge h)
  have h1 := he late
  have h2 := hl early
  nlinarith

/-- The retained-bank sanction comparison increases with the contribution
when the complete avoided loss exceeds its private monetary cost. -/
theorem sanction_return {low high others lossLow lossHigh ownLow ownHigh : ℝ}
    (calibration : (3/5 : ℝ)*(high-low) < lossLow + ownLow - (lossHigh + ownHigh)) :
    20 - (3/5 : ℝ)*low + (2/5 : ℝ)*others - (lossLow+ownLow) <
      20 - (3/5 : ℝ)*high + (2/5 : ℝ)*others - (lossHigh+ownHigh) := by
  linarith

/-- The source's retained-bank pair crosses precisely at its stated
retention threshold. No acquired bank is reset at the switch. -/
theorem sanction_crossing {retention initial limit : ℝ} (hi : initial < 0)
    (hl : 0 < limit) :
    0 < retention*initial + (1-retention)*limit ↔
      retention < limit/(limit-initial) := by
  have hd : 0 < limit-initial := by linarith
  rw [lt_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- The comparison private-cost slope rises at every finite exposure. -/
theorem cost_slope_rises {scale initial retention : ℝ}
    (hinit : initial < (3/5 : ℝ)*scale) (hr0 : 0 < retention) (hr1 : retention < 1)
    (j : ℕ) :
    (3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^j <
      (3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(j+1) := by
  rw [pow_succ]
  have hp := pow_pos hr0 j
  have hg : 0 < ((3/5 : ℝ)*scale-initial)*retention^j := mul_pos (by linarith) hp
  nlinarith

end
end MindFormal.AllocationMenus

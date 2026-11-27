import MindFormal.Tools.ScalarExit.TaylorBounds
import MindFormal.Tools.ReceiptTiming.Timing

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open scoped BigOperators

def referenceSteady : ℝ :=
  1/4-9/20*Real.exp (-8/5)-1/40*(1-Real.exp (-16/5))

def referenceShift : ℝ := 3/4*(1-Real.exp (-4/5))^2

set_option maxRecDepth 10000 in
theorem exp_four_fifths_bounds :
    (44932896/100000000:ℝ) < Real.exp (-4/5) ∧
      Real.exp (-4/5) < 44932897/100000000 := by
  have h := ScalarExit.exp_taylor_bound (x := (-4/5:ℝ)) (M := (4/5:ℝ)) (n := 14)
    (by norm_num) (by norm_num)
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem reference_bounds :
    (13516/100000:ℝ) < referenceSteady ∧ referenceSteady < 13518/100000 ∧
    (22742/100000:ℝ) < referenceShift ∧ referenceShift < 22744/100000 ∧
    (36259/100000:ℝ) < referenceSteady+referenceShift ∧
      referenceSteady+referenceShift < 36260/100000 ∧
    (-9227/100000:ℝ) < referenceSteady-referenceShift ∧
      referenceSteady-referenceShift < -9226/100000 := by
  let q := Real.exp (-4/5:ℝ)
  have hq : (44932896/100000000:ℝ) < q ∧ q < 44932897/100000000 :=
    exp_four_fifths_bounds
  have he₂ : Real.exp (-8/5:ℝ) = q^2 := by
    dsimp [q]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have he₄ : Real.exp (-16/5:ℝ) = q^4 := by
    rw [show (-16/5:ℝ)=(-8/5)+(-8/5) by ring,Real.exp_add,he₂]
    ring
  have hq₂ : (44932896/100000000:ℝ)^2 < q^2 ∧
      q^2 < (44932897/100000000:ℝ)^2 := by
    constructor <;> nlinarith [sq_nonneg (q-44932896/100000000),
      sq_nonneg (q-44932897/100000000)]
  have hq₄ : (44932896/100000000:ℝ)^4 < q^4 ∧
      q^4 < (44932897/100000000:ℝ)^4 := by
    constructor <;> nlinarith [sq_nonneg (q^2-(44932896/100000000:ℝ)^2),
      sq_nonneg (q^2-(44932897/100000000:ℝ)^2)]
  unfold referenceSteady referenceShift
  rw [he₂,he₄]
  change _ ∧ _ ∧ _ < 3/4*(1-q)^2 ∧ 3/4*(1-q)^2 < _ ∧ _
  have hd : (1-(44932897/100000000:ℝ))^2 < (1-q)^2 ∧
      (1-q)^2 < (1-(44932896/100000000:ℝ))^2 := by
    constructor <;> nlinarith [sq_nonneg (q-44932896/100000000),sq_nonneg (q-44932897/100000000)]
  dsimp only [q] at *
  constructor
  · nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2]
  constructor
  · nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2]
  constructor
  · nlinarith [hd.1]
  constructor
  · nlinarith [hd.2]
  constructor
  · nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2,hd.1,hd.2]
  constructor
  · nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2,hd.1,hd.2]
  constructor <;> nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2,hd.1,hd.2]

/-- W2.6's three outward rounded native intervals. All four coordinates in
each own-minus-other value comparison have been charged. -/
theorem native_intervals {Fₛ Fg Fb : ℝ}
    (hs : |Fₛ-referenceSteady| ≤ 4/1000)
    (hg : |Fg-(referenceSteady+referenceShift)| ≤ 4/1000)
    (hb : |Fb-(referenceSteady-referenceShift)| ≤ 4/1000) :
    13116/100000 < Fₛ ∧ Fₛ < 13918/100000 ∧
    35859/100000 < Fg ∧ Fg < 36660/100000 ∧
    -9627/100000 < Fb ∧ Fb < -8826/100000 ∧
    219/1000 < Fg-Fₛ ∧ 219/1000 < Fₛ-Fb ∧ 446/1000 < Fg-Fb := by
  have hr := reference_bounds
  have es := abs_le.mp hs
  have eg := abs_le.mp hg
  have eb := abs_le.mp hb
  rcases hr with ⟨s₀,s₁,g₀,g₁,sg₀,sg₁,sb₀,sb₁⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end
end MindFormal.ReceiptTiming

import MindFormal.Example.A617PaperConsumers.FormationRetainedReads

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem pair_floor_sum (f : Fin 6 → ℝ) (k : Fin 2) (q a b d : ℝ)
    (h : ∀ i : Fin 2, q * (if i = k then a else b) - d ≤ f (letter i)) :
    q * (a + b) - 2 * d ≤ f 0 + f 1 := by
  have h0 := h 0
  have h1 := h 1
  fin_cases k <;> norm_num [letter] at h0 h1 <;> linarith only [h0, h1]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 1 w ω)
local notation "G" => fixedPath B hB 1 w ω
include Q

theorem retained_sum_step (j : Fin w.1.val) (k : ℕ) {L la lb next : ℝ}
    (hla : 0 < la) (hlb : 0 ≤ lb) (hsmall : la ≤ 9 / 10 ∧ lb ≤ 9 / 10)
    (hsa : (1 / 10 + la) * (29 / 10) ≤ 135 / 100)
    (hsb : (1 / 10 + lb) * (29 / 10) ≤ 135 / 100)
    (hna : (1 / 10 + la) * (1531 / 1000 + 29 / 10 * L) ≤
      1 / 2 + 135 / 100 * L - 1 / 100000)
    (hnb : 0 < lb → (1 / 10 + lb) * (1531 / 1000 + 29 / 10 * L) ≤
      135 / 100 * L - 1 / 100000)
    (hn : next ≤ 3973 / 4000 * (la + lb) - 8 * innovationAllowance)
    (hL : ∀ s ∈ Icc (aperture j.val + k / 20) (aperture j.val + 3 / 10),
      L ≤ (G).x s 0 + (G).x s 1) :
    ∀ s ∈ Icc (aperture j.val + (k + 1) / 20) (aperture j.val + 3 / 10),
      next ≤ (G).x s 0 + (G).x s 1 := by
  intro s hs
  have hh := retained_aperture_step Q j
    (c := aperture j.val + k / 20) (L := L) (la := la) (lb := lb)
    (by have := Nat.cast_nonneg (α := ℝ) k; linarith) hla hlb hsmall hsa hsb hna hnb hL
    s ⟨by linarith only [hs.1], hs.2⟩
  have hp := pair_floor_sum ((G).x s) (w.2 j) _ _ _ _ hh
  linarith only [hn, hp]

/-- Six actual activity phases recover the strict printed partner
clearance. Each step covers its whole remaining aperture. -/
theorem retained_aperture_read (j : Fin w.1.val) (i : Fin 2) :
    (9133 / 100000 : ℝ) < (G).x (aperture j.val + 3 / 10) (letter i) := by
  have h0 : ∀ s ∈ Icc (aperture j.val + (0 : ℕ) / 20)
      (aperture j.val + 3 / 10), (0 : ℝ) ≤ (G).x s 0 + (G).x s 1 := by
    intro s hs
    have hab := aperture_bounds w j
    have hsH : s ∈ Icc (0 : ℝ) horizon := by
      constructor
      · norm_num at hs
        exact (by norm_num [ready] : (0 : ℝ) ≤ ready).trans (hab.1.trans hs.1)
      · exact hs.2.trans hab.2
    exact add_nonneg (Q.caps s hsH 0).1.1 (Q.caps s hsH 1).1.1
  have h1 := retained_sum_step Q j 0 (L := 0)
    (la := 2265774 / 10 ^ 7) (lb := 0) (next := 2250480 / 10 ^ 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [innovationAllowance, deliveryAmplitude]) h0
  have h2 := retained_sum_step Q j 1 (L := 2250480 / 10 ^ 7)
    (la := 2681033 / 10 ^ 7) (lb := 391277 / 10 ^ 7) (next := 3051571 / 10 ^ 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [innovationAllowance, deliveryAmplitude])
    (by norm_num at h1 ⊢; exact h1)
  have h3 := retained_sum_step Q j 2 (L := 3051571 / 10 ^ 7)
    (la := 2774705 / 10 ^ 7) (lb := 705131 / 10 ^ 7) (next := 3456347 / 10 ^ 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [innovationAllowance, deliveryAmplitude])
    (by norm_num at h2 ⊢; exact h2)
  have h4 := retained_sum_step Q j 3 (L := 3456347 / 10 ^ 7)
    (la := 2815502 / 10 ^ 7) (lb := 841824 / 10 ^ 7) (next := 3632639 / 10 ^ 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [innovationAllowance, deliveryAmplitude])
    (by norm_num at h3 ⊢; exact h3)
  have h5 := retained_sum_step Q j 4 (L := 3632639 / 10 ^ 7)
    (la := 2832112 / 10 ^ 7) (lb := 897476 / 10 ^ 7) (next := 3704413 / 10 ^ 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [innovationAllowance, deliveryAmplitude])
    (by norm_num at h4 ⊢; exact h4)
  have hh := retained_aperture_step Q j
    (c := aperture j.val + 5 / 20) (L := 3704413 / 10 ^ 7)
    (la := 2838688 / 10 ^ 7) (lb := 919508 / 10 ^ 7)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num at h5 ⊢; exact h5)
    (aperture j.val + 3 / 10) ⟨by linarith, le_rfl⟩ i
  split_ifs at hh <;> norm_num [innovationAllowance, deliveryAmplitude] at hh <;>
    linarith only [hh]

end
end MindFormal.A617PaperConsumers.Formation

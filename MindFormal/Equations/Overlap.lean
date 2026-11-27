import MindFormal.Equations.Basic
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 05.10: the two item activities at an active-branch equilibrium with full pool P. -/
def overlapItems (A B g P : ℝ) : ℝ := (A + B) / P - 2 * g

/-- 05.10: one shared associate's active equilibrium, including its self return b. -/
def overlapAssociate (A B g w b P : ℝ) : ℝ :=
  (w * overlapItems A B g P - g * P) / (P - b)

/-- 05.10.
For nonnegative total item input and 0 < P ≤ Q, the sum of the two unclipped item equilibrium
expressions at Q is no greater than at P. This is the non-strict algebraic comparison used on
05.10's active branches. -/
theorem overlap_items_antitone {A B g P Q : ℝ}
    (hAB : 0 ≤ A + B) (hP : 0 < P) (hPQ : P ≤ Q) :
    overlapItems A B g Q ≤ overlapItems A B g P := by
  exact sub_le_sub_right (div_le_div₀ hAB le_rfl hP hPQ) _

/-- 05.10.
With nonnegative total item input, gate, cue weight and return gain, return gain < P ≤ Q, and
a nonnegative associate expression at Q, that expression at Q is no greater than at P.
Equality and a zero associate expression are included; a strictly active physical branch is an
additional interpretation. -/
theorem overlap_associate_antitone {A B g w b P Q : ℝ}
    (hAB : 0 ≤ A + B) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (hb : 0 ≤ b) (hP : b < P) (hPQ : P ≤ Q)
    (hactive : 0 ≤ overlapAssociate A B g w b Q) :
    overlapAssociate A B g w b Q ≤ overlapAssociate A B g w b P := by
  have hden : 0 < P - b := sub_pos.mpr hP
  have hdenQ : 0 < Q - b := by linarith
  have hn : 0 ≤ w * overlapItems A B g Q - g * Q := by
    have hh := (le_div_iff₀ hdenQ).1 hactive
    simpa only [zero_mul] using hh
  have hS := overlap_items_antitone (g := g) hAB (by linarith) hPQ
  change (w * overlapItems A B g Q - g * Q) / (Q - b) ≤
    (w * overlapItems A B g P - g * P) / (P - b)
  have hnum : w * overlapItems A B g Q - g * Q ≤
      w * overlapItems A B g P - g * P := by
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hS), mul_nonneg hg (sub_nonneg.mpr hPQ)]
  exact div_le_div₀ (hn.trans hnum) hnum hden (by linarith)

/-- 05.10.
For the two displayed full-pool identities with matching coefficients, assume nonnegative
total item input, gate, cue weight, private-associate count and smaller overlap, a positive
return gain, both pools above that gain, and a strictly positive associate expression at the
second pool. A strictly greater overlap then forces a strictly greater pool, the finite
equilibrium comparison used in 05.10. -/
theorem overlap_pool_increases {A B g w b r base k₁ k₂ P Q : ℝ}
    (hAB : 0 ≤ A + B) (hg : 0 ≤ g) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hb : 0 < b) (hk : 0 ≤ k₁) (hkk : k₁ < k₂) (_hP : b < P) (hQ : b < Q)
    (hactive : 0 < overlapAssociate A B g w b Q)
    (hPeq : P = base + r * w * overlapItems A B g P +
      b * k₁ * overlapAssociate A B g w b P)
    (hQeq : Q = base + r * w * overlapItems A B g Q +
      b * k₂ * overlapAssociate A B g w b Q) : P < Q := by
  by_contra h
  have hQP : Q ≤ P := le_of_not_gt h
  have hS := overlap_items_antitone (g := g) hAB (by linarith : 0 < Q) hQP
  by_cases hactiveP : 0 ≤ overlapAssociate A B g w b P
  · have hAssoc := overlap_associate_antitone hAB hg hw hb.le hQ hQP hactiveP
    have hbase : r * w * overlapItems A B g P ≤ r * w * overlapItems A B g Q :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg hr hw)
    have hpart : b * k₁ * overlapAssociate A B g w b P ≤
        b * k₁ * overlapAssociate A B g w b Q :=
      mul_le_mul_of_nonneg_left hAssoc (mul_nonneg hb.le hk)
    have hstrict : b * k₁ * overlapAssociate A B g w b Q <
        b * k₂ * overlapAssociate A B g w b Q :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hkk hb) hactive
    linarith
  · have hbase : r * w * overlapItems A B g P ≤ r * w * overlapItems A B g Q :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg hr hw)
    have hpart : b * k₁ * overlapAssociate A B g w b P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le hk) (le_of_not_ge hactiveP)
    have hpartQ : 0 < b * k₂ * overlapAssociate A B g w b Q :=
      mul_pos (mul_pos hb (lt_of_le_of_lt hk hkk)) hactive
    linarith

/-- 05.10.
For positive item input and 0 < P < Q, its unclipped normalized equilibrium expression is
strictly smaller at Q. This gives a strict activity decrease on 05.10's active item branches;
clipping can otherwise leave both activities zero. -/
theorem overlap_item_decreases {A g P Q : ℝ} (hA : 0 < A) (hP : 0 < P) (hPQ : P < Q) :
    A / Q - g < A / P - g := by
  exact sub_lt_sub_right (div_lt_div_of_pos_left hA hP hPQ) _

end
end MindFormal

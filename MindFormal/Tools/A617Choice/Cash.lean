import Mathlib

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set

def rationalCash (P D w h : ℝ) := P * w * h / (P + D * h * (1 - w))
def cashThreshold (P D p h : ℝ) := p * (P + D * h) / (P + D * (p * h))

theorem cash_signs {P D w p h : ℝ} (hP : 0 < P) (hD : 0 < D)
    (hh : 0 < h) (hw : w ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    (p * h < rationalCash P D w h ↔ cashThreshold P D p h < w) ∧
    (rationalCash P D w h < p * h ↔ w < cashThreshold P D p h) ∧
    (-rationalCash P D w h < -(p * h) ↔ cashThreshold P D p h < w) ∧
    (-(p * h) < -rationalCash P D w h ↔ w < cashThreshold P D p h) := by
  have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  have hp0 := hp.1
  have hd : 0 < P + D * h * (1 - w) := by positivity
  have hdp : 0 < P + D * (p * h) := by positivity
  have he : rationalCash P D w h - p * h =
      (h * (P + D * (p * h)) / (P + D * h * (1 - w))) * (w - cashThreshold P D p h) := by
    unfold rationalCash cashThreshold
    field_simp [hd.ne', hdp.ne']
    ring
  have hc : 0 < h * (P + D * (p * h)) / (P + D * h * (1 - w)) := by positivity
  have ha : p * h < rationalCash P D w h ↔ cashThreshold P D p h < w := by
    rw [ ← sub_pos, he, mul_pos_iff_of_pos_left hc, sub_pos]
  have hb : rationalCash P D w h < p * h ↔ w < cashThreshold P D p h := by
    rw [ ← sub_neg, he]
    constructor
    · intro hn
      have hh' : w - cashThreshold P D p h < 0 := by
        by_contra h
        exact (not_lt_of_ge (mul_nonneg hc.le (le_of_not_gt h))) hn
      exact sub_neg.mp hh'
    · intro hn
      exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hn)
  exact ⟨ha, hb, by simpa only [neg_lt_neg_iff] using ha,
    by simpa only [neg_lt_neg_iff] using hb⟩

theorem nonzero_lower_threshold {A P D p h z : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hD : 0 < D)
    (hz : 0 ≤ z) (hzh : z < h) (hp : p ∈ Icc (0 : ℝ) 1) :
    let F := fun x ↦ A * x / (P + D * x)
    (F (p * h + (1 - p) * z) - F z) / (F h - F z) =
      p * (P + D * h) / (P + D * (p * h + (1 - p) * z)) := by
  dsimp only
  have hh : 0 ≤ h := hz.trans hzh.le
  have hm : 0 ≤ p * h + (1 - p) * z := add_nonneg (mul_nonneg hp.1 hh)
    (mul_nonneg (sub_nonneg.mpr hp.2) hz)
  have hzD : P + D * z ≠ 0 := ne_of_gt (by positivity)
  have hhD : P + D * h ≠ 0 := ne_of_gt (by positivity)
  have hmD : P + D * (p * h + (1 - p) * z) ≠ 0 := ne_of_gt (by positivity)
  have hdiff : A * h / (P + D * h) - A * z / (P + D * z) ≠ 0 := by
    have he : A * h / (P + D * h) - A * z / (P + D * z) =
        A * P * (h - z) / ((P + D * h) * (P + D * z)) := by field_simp; ring
    rw [he]
    exact ne_of_gt (by positivity)
  apply (div_eq_iff hdiff).mpr
  field_simp
  ring

end
end MindFormal.A617Choice

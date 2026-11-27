import Mathlib

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section

def singleShare (S g J : ℝ) : ℝ := max (J / (S + J) - g) 0

/-- PT1 section 3, finite differences of the actual clipped share on its
active branch. This is finite algebra, without a generator or mean claim. -/
theorem single_channel_active {S g J h : ℝ} (hS : 0 < S) (hh : 0 < h)
    (hJ : 0 ≤ J - h) (ha : g ≤ (J - h) / (S + J - h)) :
    singleShare S g (J + h) - singleShare S g J = S * h / ((S + J) * (S + J + h)) ∧
    singleShare S g J - singleShare S g (J - h) = S * h / ((S + J) * (S + J - h)) ∧
    (singleShare S g J - singleShare S g (J - h)) /
      (singleShare S g (J + h) - singleShare S g J) = (S + J + h) / (S + J - h) ∧
    1 < (S + J + h) / (S + J - h) ∧
    singleShare S g (J + h) - singleShare S g J <
      singleShare S g J - singleShare S g (J - h) := by
  have hm : 0 < S + J - h := by linarith
  have hp : 0 < S + J := by linarith
  have hu : 0 < S + J + h := by linarith
  have ha0 : g ≤ J / (S + J) := ha.trans (by
    apply (div_le_div_iff₀ hm hp).mpr
    nlinarith [mul_pos hS hh])
  have ha1 : g ≤ (J + h) / (S + J + h) := ha0.trans (by
    apply (div_le_div_iff₀ hp hu).mpr
    nlinarith [mul_pos hS hh])
  have hl : singleShare S g (J - h) = (J - h) / (S + J - h) - g := by
    unfold singleShare
    rw [show S + (J - h) = S + J - h by ring, max_eq_left (sub_nonneg.mpr ha)]
  have hc : singleShare S g J = J / (S + J) - g := max_eq_left (sub_nonneg.mpr ha0)
  have hr : singleShare S g (J + h) = (J + h) / (S + J + h) - g := by
    unfold singleShare
    rw [show S + (J + h) = S + J + h by ring, max_eq_left (sub_nonneg.mpr ha1)]
  rw [hl, hc, hr]
  have gain : (J + h) / (S + J + h) - g - (J / (S + J) - g) = S * h / ((S + J) * (S + J + h)) := by
    field_simp [hp.ne', hu.ne']
    ring
  have loss : J / (S + J) - g - ((J - h) / (S + J - h) - g) = S * h / ((S + J) * (S + J - h)) := by
    field_simp [hp.ne', hm.ne']
    ring
  rw [gain, loss]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · field_simp [hS.ne', hh.ne', hp.ne', hu.ne', hm.ne']
  · exact (one_lt_div hm).mpr (by linarith)
  · apply (div_lt_div_iff₀ (mul_pos hp hu) (mul_pos hp hm)).mpr
    nlinarith [mul_pos (mul_pos hS hh) (mul_pos hp hh)]

/-- The decrement magnitude has positive second derivative. Thus this
single normalized channel does not give diminishing loss sensitivity. -/
theorem single_channel_loss_curvature {S P h : ℝ} (hS : 0 < S) (hP : 0 < P)
    (hh : h < P) :
    HasDerivAt (fun z : ℝ ↦ S * z / (P * (P - z))) (S / (P - h) ^ 2) h ∧
    HasDerivAt (fun z : ℝ ↦ S / (P - z) ^ 2) (2 * S / (P - h) ^ 3) h ∧
    0 < 2 * S / (P - h) ^ 3 := by
  have hd : P - h ≠ 0 := (sub_pos.mpr hh).ne'
  have hn : HasDerivAt (fun z : ℝ ↦ S * z) S h := by
    convert (hasDerivAt_id h).const_mul S using 1 <;> simp
  have hl : HasDerivAt (fun z : ℝ ↦ P - z) (-1) h := by
    convert (hasDerivAt_const h P).sub (hasDerivAt_id h) using 1
    · funext z
      rfl
    · norm_num
  refine ⟨?_, ?_, div_pos (by linarith) (pow_pos (sub_pos.mpr hh) 3)⟩
  · convert hn.div (hl.const_mul P) (mul_ne_zero hP.ne' hd) using 1
    field_simp [hP.ne', hd]
    ring
  · convert (hasDerivAt_const h S).div
      (hl.pow 2) (pow_ne_zero 2 hd) using 1
    dsimp only [Pi.pow_apply]
    field_simp [hd]
    ring

theorem single_channel_cutoff {S g J : ℝ} (hS : 0 < S)
    (hg1 : g < 1) (hJ : 0 ≤ J) :
    (singleShare S g J = 0 ↔ J ≤ g * S / (1 - g)) ∧
    (0 < singleShare S g J ↔ g * S / (1 - g) < J) := by
  have hp : 0 < S + J := by linarith
  have hd : 0 < 1 - g := sub_pos.mpr hg1
  have he : J / (S + J) - g ≤ 0 ↔ J ≤ g * S / (1 - g) := by
    rw [sub_nonpos, div_le_iff₀ hp, le_div_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  constructor
  · simpa only [singleShare, max_eq_right_iff] using he
  · rw [singleShare, lt_max_iff]
    simp only [lt_self_iff_false, or_false]
    rw [ ← not_le, he, not_le]

theorem single_channel_floor_reversal {S g J h : ℝ}
    (hS : 0 < S) (hg1 : g < 1)
    (hl : 0 < J - h) (hc : J < g * S / (1 - g)) (hu : g * S / (1 - g) < J + h) :
    singleShare S g J - singleShare S g (J - h) = 0 ∧
    0 < singleShare S g (J + h) - singleShare S g J := by
  have hJ : 0 ≤ J := by linarith
  have hz := (single_channel_cutoff hS hg1 hJ).1.mpr hc.le
  have hlz := (single_channel_cutoff hS hg1 hl.le).1.mpr (by linarith)
  have hp := (single_channel_cutoff hS hg1 (by linarith : 0 ≤ J + h)).2.mpr hu
  simpa only [hz, hlz, sub_self, sub_zero] using And.intro (rfl : (0 : ℝ) = 0) hp

theorem single_channel_clipped_test (S g J h : ℝ) :
    (singleShare S g J - singleShare S g (J - h) <
      singleShare S g (J + h) - singleShare S g J ↔
        2 * singleShare S g J < singleShare S g (J + h) + singleShare S g (J - h)) := by
  constructor <;> intro h <;> linarith

end
end MindFormal.A617Choice

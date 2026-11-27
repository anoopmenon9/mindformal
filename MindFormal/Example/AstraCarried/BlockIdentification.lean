import MindFormal.Example.AstraCarried.HeldBank
import MindFormal.Tools.AstraCarried.IntegralWindow

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N : ℕ}

/-- The complete step bank on each coholding block is the printed affine
map applied to its actual entering bank. Endpoint conventions for the step
display have zero integral cost. All intervening blocks remain in that start. -/
theorem bank_block_identification (P : Parameters) {H c L : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hcH : c + L ≤ H)
    (a : ℝ → Fin N → ℝ) (W : ℝ → RelationBank N) (hW : Continuous W)
    (hi : IntervalIntegrable
      (fun t ↦ calendarRelation P a a (fun _ ↦ 0) t (W t)) volume 0 H)
    (he : ∀ t ∈ Icc 0 H, W t = W 0 + ∫ s in (0 : ℝ)..t,
      calendarRelation P a a (fun _ ↦ 0) s (W s))
    (b : Fin N → ℝ) (hb : ∀ i, 0 ≤ b i) (hb2 : 0 < ∑ i, b i ^ 2)
    (hblock : ∀ t ∈ Ioc c (c + L), a t = b) :
    ∀ t ∈ Icc 0 L, W (c + t) = heldBank P b (W c) t := by
  let w := fun t ↦ W (c + t)
  let z := heldBank P b (W c)
  let f := fun t ↦ calendarRelation P (fun _ ↦ b) (fun _ ↦ b) (fun _ ↦ 0) t (w t)
  let g := fun t ↦ calendarRelation P (fun _ ↦ b) (fun _ ↦ b) (fun _ ↦ 0) t (z t)
  have hw : Continuous w := hW.comp (continuous_const.add continuous_id)
  have hz : Continuous z := heldBank_continuous P b hb hb2 (W c)
  have hfc : Continuous f :=
    (calendarRelation_continuous P continuous_const continuous_const continuous_const).comp
      (continuous_id.prodMk hw)
  have hgc : Continuous g :=
    (calendarRelation_continuous P continuous_const continuous_const continuous_const).comp
      (continuous_id.prodMk hz)
  have hwe : ∀ t ∈ Icc 0 L, w t = w 0 + ∫ s in (0 : ℝ)..t, f s := by
    intro t ht
    have hh := integral_window hc hL hcH W _ hi he t ht
    dsimp only [w]
    rw [add_zero]
    rw [hh]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro s hs
    have ha := hblock (c + s) ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    funext ij
    simp only [f, w, calendarRelation, ha]
  have hze : ∀ t ∈ Icc 0 L, z t = z 0 + ∫ s in (0 : ℝ)..t, g s := by
    intro t _
    rw [show z 0 = W c from heldBank_zero P b (W c)]
    exact heldBank_integral P b hb hb2 (W c) t
  have hcmp := integral_stability (D := 0)
    (calendarRelationL_nonneg N P (norm_nonneg b) (norm_nonneg b))
    w z f g (fun _ ↦ 0) hw hz (hfc.intervalIntegrable 0 L)
    (hgc.intervalIntegrable 0 L) intervalIntegrable_const hwe hze
    (fun t _ ↦ by
      have h := (calendarRelation_lipschitz (t := t) P (fun _ ↦ b) (fun _ ↦ b) (fun _ ↦ 0)
        (norm_nonneg b) (norm_nonneg b) (fun i ↦ norm_le_pi_norm b i)
        (fun i ↦ norm_le_pi_norm b i)).dist_le_mul (w t) (z t)
      rw [dist_eq_norm, dist_eq_norm] at h
      change ‖f t - g t‖ ≤ calendarRelationL N P ‖b‖ ‖b‖ * ‖w t - z t‖ at h
      exact h.trans_eq (add_zero _).symm)
    (by intro t _; simp)
  intro t ht
  have he0 : w 0 = z 0 := by simp [w, z, heldBank_zero]
  have hh := hcmp t ht
  rw [he0, sub_self, norm_zero, zero_add, zero_mul] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

end
end MindFormal.AstraCarried

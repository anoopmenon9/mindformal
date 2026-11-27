import MindFormal.Tools.A617Judgment.EpisodeLinearClip
set_option linter.style.header false

/-! Exact positive-part integration of an affine numerator over an affine
positive denominator. The active interval is computed for every slope. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory

def logPrimitive (C E D B g z : ℝ) : ℝ :=
  (C/D-g)*z+(E*D-C*B)/D^2*Real.log (D*z+B)

theorem logPrimitive_derivative {C E D B g z : ℝ}
    (hD : 0 < D) (hz : 0 < D * z + B) :
    HasDerivAt (logPrimitive C E D B g) ((C*z+E)/(D*z+B)-g) z := by
  have hd := ((hasDerivAt_id z).const_mul (C/D-g)).add
    (((((hasDerivAt_id z).const_mul D).add_const B).log (ne_of_gt hz)).const_mul
      ((E*D-C*B)/D^2))
  convert hd using 1
  · rfl
  · simp only [id_eq,mul_one]
    have hc := mul_inv_cancel₀ (ne_of_gt hz)
    field_simp [ne_of_gt hD,ne_of_gt hz]
    linear_combination C*hc

theorem clipped_fraction_eq {C E D B g z : ℝ} (hz : 0 < D * z + B) :
    (C*z+E)/(D*z+B)-g=((C-g*D)*z+(E-g*B))/(D*z+B) := by
  apply (eq_div_iff (ne_of_gt hz)).mpr
  rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt hz)]
  ring

theorem clipped_log_integral {C E D B g v : ℝ} (hv : 1 ≤ v) (hD : 0 < D)
    (hden : ∀ z ∈ Icc 1 v, 0 < D * z + B) :
    let W := linearWindow v (C-g*D) (E-g*B) hv
    (∫ z in (1 : ℝ)..v, max ((C*z+E)/(D*z+B)-g) 0)=
      logPrimitive C E D B g W.hi-logPrimitive C E D B g W.lo := by
  intro W
  let f := fun z : ℝ ↦ max ((C*z+E)/(D*z+B)-g) 0
  let r := fun z : ℝ ↦ (C*z+E)/(D*z+B)-g
  have hr : ContinuousOn r (Icc 1 v) :=
    (((continuous_const.mul continuous_id).add continuous_const).continuousOn.div
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      (fun z hz ↦ ne_of_gt (hden z hz))).sub continuousOn_const
  have hf : ContinuousOn f (Icc 1 v) := hr.sup continuousOn_const
  have hi {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
      IntervalIntegrable f volume a b :=
    (hf.mono (fun z hz ↦ ⟨ha.trans hz.1,hz.2.trans hb⟩)).intervalIntegrable_of_Icc hab
  have hleft : (∫ z in (1 : ℝ)..W.lo, f z)=0 := by
    calc
      _ = ∫ _ in (1 : ℝ)..W.lo, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall fun z hz ↦ by
          rw [uIoc_of_le W.one_le_lo] at hz
          dsimp [f]
          rw [clipped_fraction_eq (hden z ⟨hz.1.le,hz.2.trans
            (W.lo_le_hi.trans W.hi_le_v)⟩)]
          exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (W.left z hz)
            (hden z ⟨hz.1.le,hz.2.trans (W.lo_le_hi.trans W.hi_le_v)⟩).le)
      _ = 0 := by simp
  have hright : (∫ z in W.hi..v, f z)=0 := by
    calc
      _ = ∫ _ in W.hi..v, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall fun z hz ↦ by
          rw [uIoc_of_le W.hi_le_v] at hz
          have h1 : 1 ≤ z := W.one_le_lo.trans (W.lo_le_hi.trans hz.1.le)
          dsimp [f]
          rw [clipped_fraction_eq (hden z ⟨h1,hz.2⟩)]
          exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (W.right z hz)
            (hden z ⟨h1,hz.2⟩).le)
      _ = 0 := by simp
  have hmid : (∫ z in W.lo..W.hi, f z)=∫ z in W.lo..W.hi, r z := by
    apply intervalIntegral.integral_congr_ae
    exact Filter.Eventually.of_forall fun z hz ↦ by
      rw [uIoc_of_le W.lo_le_hi] at hz
      have hd := hden z ⟨W.one_le_lo.trans hz.1.le,hz.2.trans W.hi_le_v⟩
      dsimp [f,r]
      apply max_eq_left
      rw [clipped_fraction_eq hd]
      exact div_nonneg (W.inside z hz) hd.le
  have hprim : (∫ z in W.lo..W.hi, r z)=
      logPrimitive C E D B g W.hi-logPrimitive C E D B g W.lo := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro z hz
      rw [uIcc_of_le W.lo_le_hi] at hz
      exact logPrimitive_derivative hD
        (hden z ⟨W.one_le_lo.trans hz.1,hz.2.trans W.hi_le_v⟩)
    · exact (hr.mono (fun z hz ↦
        ⟨W.one_le_lo.trans hz.1,hz.2.trans W.hi_le_v⟩)).intervalIntegrable_of_Icc W.lo_le_hi
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hi (le_refl 1) W.one_le_lo (W.lo_le_hi.trans W.hi_le_v))
    (hi W.one_le_lo W.lo_le_hi W.hi_le_v)
  have hsum2 := intervalIntegral.integral_add_adjacent_intervals
    (hi (le_refl 1) (W.one_le_lo.trans W.lo_le_hi) W.hi_le_v)
    (hi (W.one_le_lo.trans W.lo_le_hi) W.hi_le_v (le_refl v))
  rw [hleft,hmid,hprim,zero_add] at hsum
  rw [← hsum2,hright,add_zero,← hsum]

end
end MindFormal.A617Judgment.Episodes

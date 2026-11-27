import MindFormal.Run.ReferenceConvolution
import MindFormal.Chapters.Ch10.Native
set_option linter.style.header false

/-! LG1.9's finite delays, including all zero-wait branches. Reference
envelopes concern the complete verified reference, and own envelopes use the
original activity innovation and reflecting floor.
-/
namespace MindFormal.Logic.ActivityDelay
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- Source log-plus convention, with the nonpositive numerator branch
explicit. For positive D this is max(0, log(D/gamma))/nu. -/
def delay (ν D γ : ℝ) : ℝ :=
  if D ≤ 0 then 0 else max 0 (Real.log (D / γ)) / ν

theorem delay_nonneg {ν D γ : ℝ} (hν : 0 < ν) : 0 ≤ delay ν D γ := by
  unfold delay
  split_ifs
  · exact le_rfl
  · exact div_nonneg (le_max_left _ _) hν.le

theorem delay_zero {ν D γ : ℝ} (hγ : 0 < γ) (hD : D ≤ γ) :
    delay ν D γ = 0 := by
  unfold delay
  split_ifs with hd
  · rfl
  · have hp : 0 < D / γ := div_pos (lt_of_not_ge hd) hγ
    have hr : D / γ ≤ 1 := (div_le_one hγ).mpr hD
    rw [max_eq_left (Real.log_nonpos hp.le hr), zero_div]

theorem decayed_gap {ν D γ t : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (hd : delay ν D γ ≤ t) :
    D * Real.exp (-ν * t) ≤ γ := by
  by_cases hD : D ≤ 0
  · have := mul_nonpos_of_nonpos_of_nonneg hD (Real.exp_pos (-ν * t)).le
    linarith
  · have hDp : 0 < D := lt_of_not_ge hD
    have hl : Real.log (D / γ) ≤ ν * t := by
      have hd' : max 0 (Real.log (D / γ)) / ν ≤ t := by
        simpa only [delay, hD, ↓reduceIte] using hd
      exact (le_max_right _ _).trans (by
        simpa only [mul_comm] using (div_le_iff₀ hν).mp hd')
    have he := Real.exp_le_exp.mpr (neg_le_neg hl)
    have hei : Real.exp (-Real.log (D / γ)) = γ / D := by
      rw [Real.exp_neg, Real.exp_log (div_pos hDp hγ), inv_div]
    rw [hei] at he
    have hm := mul_le_mul_of_nonneg_left he hDp.le
    have hc : D * (γ / D) = γ := by field_simp
    simpa only [neg_mul] using hm.trans_eq hc

theorem falling_curve {ν X α γ t : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (hd : delay ν (X - α + 2 * γ) γ ≤ t) :
    referenceActivity ν (α - 2 * γ) X t ≤ α - γ := by
  have h := decayed_gap hν hγ hd
  dsimp [referenceActivity]
  nlinarith

theorem rising_curve {ν x₀ α γ t : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (hd : delay ν (α + 2 * γ - x₀) γ ≤ t) :
    α + γ ≤ referenceActivity ν (α + 2 * γ) x₀ t := by
  have h := decayed_gap hν hγ hd
  dsimp [referenceActivity]
  nlinarith

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem reference_falling {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) {a t X α γ : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (htH : t ≤ H) (hγ : 0 < γ)
    (hx : R.path.IccExtend H.coe_nonneg a (.inr (.inl i)) ≤ X)
    (henv : ∀ s ∈ Ioc a t, R.target i s ≤ α - 2 * γ)
    (hd : delay d.activity.ν (X - α + 2 * γ) γ ≤ t - a) :
    R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) ≤ α - γ := by
  have hb := (learningReference_activity_bounds R i ha hat htH).2 henv
  have hcurve := falling_curve d.activity.ν_pos hγ hd
  have hm : referenceActivity d.activity.ν (α - 2 * γ)
      (R.path.IccExtend H.coe_nonneg a (.inr (.inl i))) (t - a) ≤
      referenceActivity d.activity.ν (α - 2 * γ) X (t - a) := by
    dsimp [referenceActivity]
    gcongr
    exact hx
  exact hb.trans (hm.trans hcurve)

theorem reference_rising {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) {a t α γ : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (htH : t ≤ H) (hγ : 0 < γ)
    (henv : ∀ s ∈ Ioc a t, α + 2 * γ ≤ R.target i s)
    (hd : delay d.activity.ν
      (α + 2 * γ - R.path.IccExtend H.coe_nonneg a (.inr (.inl i))) γ ≤ t - a) :
    α + γ ≤ R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) := by
  exact (rising_curve d.activity.ν_pos hγ hd).trans
    ((learningReference_activity_bounds R i ha hat htH).1 henv)

/-- The displayed source rising delay suffices from every physical
entering activity; the sharper delay above includes already-qualified starts. -/
theorem rising_source_delay {ν α γ x₀ : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    (hα : 0 < α) (hx : 0 ≤ x₀) :
    delay ν (α + 2 * γ - x₀) γ ≤ Real.log ((α + 2 * γ) / γ) / ν := by
  have hp : 1 < (α + 2 * γ) / γ := (lt_div_iff₀ hγ).mpr (by linarith)
  have hlog : 0 ≤ Real.log ((α + 2 * γ) / γ) :=
    Real.log_nonneg hp.le
  unfold delay
  split_ifs with hd
  · exact div_nonneg hlog hν.le
  · apply div_le_div_of_nonneg_right _ hν.le
    apply max_le hlog
    exact Real.log_le_log (div_pos (lt_of_not_ge hd) hγ)
      (div_le_div_of_nonneg_right (by linarith) hγ.le)

theorem reference_rising_source {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) {a t α γ : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (htH : t ≤ H) (hγ : 0 < γ) (hα : 0 < α)
    (henv : ∀ s ∈ Ioc a t, α + 2 * γ ≤ R.target i s)
    (hd : Real.log ((α + 2 * γ) / γ) / d.activity.ν ≤ t - a) :
    α + γ ≤ R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) := by
  have hx : 0 ≤ R.path.IccExtend H.coe_nonneg a (.inr (.inl i)) :=
    (R.realPath a).property.1 i
  exact reference_rising R i ha hat htH hγ henv
    ((rising_source_delay d.activity.ν_pos hγ hα hx).trans hd)

end
end MindFormal.Logic.ActivityDelay

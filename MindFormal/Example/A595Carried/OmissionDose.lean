import MindFormal.Example.A595Carried.OmissionCap
import MindFormal.Run.A595Carried.NeutralDoseBounds

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N)

def dose (i j : Fin N) (t : ℝ) : ℝ :=
  P.m*mindTrace ((reference P D).state t) j ()*
    ((1-P.β)*D.input t i+P.β*mindActivity ((reference P D).state t) i)

def loss (i j : Fin N) (t : ℝ) : ℝ :=
  P.m*((1-P.β)*mindTrace ((reference P D).state t) j ()*
    (∑ l,mindRelation ((reference P D).state t) i l*
      mindActivity ((reference P D).state t) l)+
    P.β*mindActivity ((reference P D).state t) i*
      mindRelation ((reference P D).state t) i j)

theorem dose_identity (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    assembledDrift (reference P D).data ((reference P D).input t)
      ((reference P D).pulse t) ((reference P D).state t) (.inl (i,j))+
      loss P D i j t=dose P D i j t := by
  rw [reference_relation_field P D t ht]
  unfold loss dose
  ring

theorem loss_continuous (i j : Fin N) : Continuous (loss P D i j) := by
  unfold loss mindTrace mindRelation mindActivity
  fun_prop

theorem dose_integrable (i j : Fin N) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    IntervalIntegrable (dose P D i j) volume a t := by
  have hi := (physicalGlobal_drift_coordinate_integrable (reference P D) (.inl (i,j)) ha hat).add
    ((loss_continuous P D i j).intervalIntegrable a t)
  apply hi.congr
  intro s hs
  rw [uIoc_of_le hat] at hs
  exact dose_identity P D i j (ha.trans hs.1.le)

theorem dose_nonnegative (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ dose P D i j t := by
  have hc := reference_caps P D t ht
  exact mul_nonneg (mul_nonneg P.m_pos.le (hc.2 j).1)
    (add_nonneg (mul_nonneg (by linarith [P.β_lt_one]) (D.bounds t i).1)
      (mul_nonneg P.β_pos.le (hc.1 i).1))

theorem loss_bound {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ K)
    (i j : Fin N) : |loss P D i j t| ≤ P.m*(N+1)*K := by
  exact neutral_loss_bound _ P.m_pos.le P.β_pos.le P.β_lt_one.le hK
    (fun l ↦ ⟨(reference_caps P D t ht).1 l |>.1,
      ((reference_caps P D t ht).1 l |>.2).trans (by nlinarith [sq_nonneg P.m])⟩)
    (reference_caps P D t ht).2 hw i j

/-- The acquired dose is evaluated on the actual full reference's
activities and traces. Both losses, all predictors and the whole tail remain
in the stated quantitative discrepancy. -/
theorem dose_error {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ s ∈ Icc (0 : ℝ) t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i j : Fin N) :
    |mindRelation ((reference P D).state t) i j-
      ∫ s in (0:ℝ)..t,dose P D i j s| ≤ P.m*(N+1)*K*t := by
  have hi := physicalGlobal_drift_coordinate_integrable (reference P D) (.inl (i,j)) le_rfl ht
  have hd := dose_integrable P D i j le_rfl ht
  have he : mindRelation ((reference P D).state t) i j-
      (∫ s in (0:ℝ)..t,dose P D i j s)=-(∫ s in (0:ℝ)..t,loss P D i j s) := by
    have h := D.program.reference_equation (mind N P 1)
      (admission N P (by norm_num)) (start N) t ht (.inl (i,j))
    change mindRelation ((reference P D).state t) i j=0+_+0 at h
    simp only [zero_add,add_zero] at h
    change mindRelation ((reference P D).state t) i j=
      ∫ s in (0:ℝ)..t,assembledDrift (reference P D).data ((reference P D).input s)
        ((reference P D).pulse s) ((reference P D).state s) (.inl (i,j)) at h
    rw [h,← intervalIntegral.integral_sub hi hd,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    linarith [dose_identity P D i j hs.1.le]
  rw [he,abs_neg]
  have ha : |∫ s in (0:ℝ)..t,loss P D i j s| ≤
      ∫ s in (0:ℝ)..t,|loss P D i j s| :=
    intervalIntegral.abs_integral_le_integral_abs ht
  have h := intervalIntegral.integral_mono_on (μ := volume) ht
    ((loss_continuous P D i j).abs.intervalIntegrable 0 t)
    (intervalIntegrable_const (c := P.m*(N+1)*K))
    (fun s hs ↦ loss_bound P D hs.1 hK (hw s hs) i j)
  apply ha.trans
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t] using h

end
end MindFormal.A595Carried.Omission

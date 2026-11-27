import MindFormal.Example.A595Carried.OpponentTargets

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open OmissionLeading

variable {P : Parameters} {D : Display 3} {a K d b : ℝ}
  (B : OpponentBounds P D a K d b)
include B

def opponentRate (β x r t : ℝ) : ℝ := carriedPresence x r t*(β*Z1 t/4-(1-β)*Z0 t/2)

theorem OpponentBounds.write_lead {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |assembledDrift (reference P D).data ((reference P D).input (a+t))
      ((reference P D).pulse (a+t)) ((reference P D).state (a+t)) (.inl (1,2))-
      P.m*mindRelation ((reference P D).state a) 1 0*
        opponentRate P.β (mindActivity ((reference P D).state a) 2)
          (mindTrace ((reference P D).state a) 2 ()) t| ≤ opponentWriteError P K d b := by
  let s := (reference P D).state (a+t)
  let w := mindRelation ((reference P D).state a) 1 0
  have hc := reference_caps P D (a+t) (add_nonneg B.a_nonneg ht.1)
  have hk := B.K_bounds.1
  have hd := B.d_nonneg
  have hz := omission_filter_bounds ht.1
  have hw : |w| ≤ K := B.weights a ⟨le_rfl,by linarith⟩ 1 0
  have hlead (Z : ℝ) (hZ : Z ∈ Icc (0 : ℝ) 1) (q : ℝ) (hq : 1 ≤ q) :
      |w*Z/q| ≤ K := by
    have hq0 : 0 < q := by linarith
    rw [abs_div,abs_mul,abs_of_pos hq0,abs_of_nonneg hZ.1]
    have hm := mul_le_mul hw hZ.2 hZ.1 hk
    exact (div_le_div_of_nonneg_right (by simpa only [mul_one] using hm) hq0.le).trans
      (div_le_self hk hq)
  have hh := neutral_leading_error (m := P.m) (β := P.β)
    (r := mindTrace s 2 ()) (r₀ := carriedPresence
      (mindActivity ((reference P D).state a) 2) (mindTrace ((reference P D).state a) 2 ()) t)
    (x := mindActivity s 1) (x₀ := w*Z1 t/4)
    (W := mindRelation s 1 2) (p := ∑ j,mindRelation s 1 j*mindActivity s j)
    (p₀ := w*Z0 t/2) (Ep := opponentPredictionError P K d b)
    (Ex := opponentReceiverError P K d b) (Er := 3*K) (K := K) (Y := d+3*K)
    P.m_pos.le ⟨P.β_pos.le,P.β_lt_one.le⟩
    (by rw [abs_of_nonneg (hc.2 2).1]; exact (hc.2 2).2)
    (by rw [abs_of_nonneg (hc.1 1).1]; exact B.receiver_activity ht)
    (B.at_weights ht 1 2) (hlead _ hz.1 _ (by norm_num)) (hlead _ hz.2 _ (by norm_num))
    (B.prediction ht) (B.receiver_lead ht hw0) (B.third_trace ht)
    hk (by positivity) B.error_nonnegative.1 B.error_nonnegative.2.1 (by positivity)
  rw [reference_relation_field P D (a+t) (add_nonneg B.a_nonneg ht.1),
    B.unfed (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ 1 (by decide),zero_sub]
  convert hh using 1 <;> dsimp only [s,w,opponentRate,opponentWriteError] <;> ring_nf

theorem OpponentBounds.endpoint_error
    (hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |mindRelation ((reference P D).state (a+1)) 1 2-
      mindRelation ((reference P D).state a) 1 2-
      P.m*mindRelation ((reference P D).state a) 1 0*
        (∫ t in (0 : ℝ)..1,opponentRate P.β
          (mindActivity ((reference P D).state a) 2)
          (mindTrace ((reference P D).state a) 2 ()) t)| ≤ opponentWriteError P K d b := by
  let F : ℝ → ℝ := fun t ↦ assembledDrift (reference P D).data
    ((reference P D).input (a+t)) ((reference P D).pulse (a+t))
    ((reference P D).state (a+t)) (.inl (1,2))
  let L : ℝ → ℝ := fun t ↦ P.m*mindRelation ((reference P D).state a) 1 0*
    opponentRate P.β (mindActivity ((reference P D).state a) 2)
      (mindTrace ((reference P D).state a) 2 ()) t
  have hi₀ := physicalGlobal_drift_coordinate_integrable (reference P D) (.inl (1,2))
    B.a_nonneg (by linarith : a ≤ a+1)
  have hi : IntervalIntegrable F volume 0 1 := by
    simpa only [sub_self,add_sub_cancel_left] using hi₀.comp_add_left a
  have hc : Continuous L := by unfold L opponentRate carriedPresence Z0 Z1; fun_prop
  have he := physicalGlobal_increment (reference P D) (.inl (1,2)) rfl B.a_nonneg
    (by linarith : a ≤ a+1)
  change mindRelation ((reference P D).state (a+1)) 1 2-
    mindRelation ((reference P D).state a) 1 2=(∫ t in a..(a+1),
      assembledDrift (reference P D).data ((reference P D).input t)
        ((reference P D).pulse t) ((reference P D).state t) (.inl (1,2)))+(0-0) at he
  rw [sub_self,add_zero] at he
  have hs : (∫ t in (0 : ℝ)..1,F t)=∫ t in a..(a+1),
      assembledDrift (reference P D).data ((reference P D).input t)
        ((reference P D).pulse t) ((reference P D).state t) (.inl (1,2)) := by
    dsimp only [F]
    rw [intervalIntegral.integral_comp_add_left
      (fun t : ℝ ↦ assembledDrift (reference P D).data ((reference P D).input t)
        ((reference P D).pulse t) ((reference P D).state t) (.inl (1,2))) a]
    simp only [add_zero]
  have hL : P.m*mindRelation ((reference P D).state a) 1 0*
      (∫ t in (0 : ℝ)..1,opponentRate P.β
        (mindActivity ((reference P D).state a) 2)
        (mindTrace ((reference P D).state a) 2 ()) t)=∫ t in (0 : ℝ)..1,L t := by
    rw [intervalIntegral.integral_const_mul]
  rw [he,← hs,hL,← intervalIntegral.integral_sub hi (hc.intervalIntegrable 0 1)]
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0 : ℝ) ≤ 1)).trans
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hi.sub (hc.intervalIntegrable 0 1)).abs intervalIntegrable_const
    (fun t ht ↦ B.write_lead ht hw0)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] using hh

end
end MindFormal.A595Carried.Omission

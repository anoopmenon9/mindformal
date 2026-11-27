import MindFormal.Example.A595Carried.OmissionPracticeReceiver

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open OmissionLeading

variable {P : Parameters} {D : Display 2} {a T K d G : ℝ}
  (B : PracticeBounds P D a T K d G)
include B

/-- Identification of RC5's leading signed write with the complete II
field. Both its prediction loss and binding loss are paid in the remainder. -/
theorem PracticeBounds.write_lead {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |assembledDrift (reference P D).data ((reference P D).input (a+t))
      ((reference P D).pulse (a+t)) ((reference P D).state (a+t)) (.inl (1,0))-
      P.m*mindRelation ((reference P D).state a) 1 0*rate P.β t| ≤ writeError P K d G T := by
  let s := (reference P D).state (a+t)
  let w := mindRelation ((reference P D).state a) 1 0
  have hK := B.K_bounds.1
  have hd := B.d_nonneg
  have hG := B.G_nonneg
  have hm := P.m_pos
  have ht0 := add_nonneg B.a_nonneg ht.1
  have hcaps := reference_caps P D (a+t) ht0
  have hZ := omission_filter_bounds ht.1
  have hwK : w ≤ K := (le_abs_self w).trans B.initial_link
  have hp0 : |w*Z0 t/2| ≤ K := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hw0 hZ.1.1) (by norm_num))]
    nlinarith [mul_le_mul_of_nonneg_left hZ.1.2 hw0]
  have hx0 : |w*Z1 t/4| ≤ K := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hw0 hZ.2.1) (by norm_num))]
    nlinarith [mul_le_mul_of_nonneg_left hZ.2.2 hw0]
  have hr : |mindTrace s 0 ()| ≤ 1 := by
    rw [abs_of_nonneg (hcaps.2 0).1]
    exact (hcaps.2 0).2
  have hx : |mindActivity s 1| ≤ d+2*K := by
    rw [abs_of_nonneg (hcaps.1 1).1]
    exact B.receiver_activity ht
  have hEr : 0 ≤ traceError P K d G := by
    unfold traceError cueError targetError
    positivity
  have hh := neutral_leading_error P.m_pos.le ⟨P.β_pos.le,P.β_lt_one.le⟩ hr hx
    (B.at_weights ht 1 0) hp0 hx0 (B.prediction_lead ht hw0) (B.receiver_lead ht hw0)
    (B.cue_trace ht) hK (show 0 ≤ d+2*K by positivity)
    B.error_nonnegative.1 B.error_nonnegative.2.2.1 hEr
  rw [reference_relation_field P D (a+t) ht0,B.unfed t ht,zero_sub]
  have he : P.m*((1-P.β)*(Z1 t/2)*(-(w*Z0 t/2))+
      P.β*(w*Z1 t/4)*(Z1 t/2))=P.m*w*rate P.β t := by unfold rate; ring
  rw [he] at hh
  exact hh

theorem PracticeBounds.net_error {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |mindRelation ((reference P D).state (a+t)) 1 0-
      mindRelation ((reference P D).state a) 1 0-
      P.m*mindRelation ((reference P D).state a) 1 0*net P.β t| ≤ writeError P K d G T*t := by
  let F : ℝ → ℝ := fun s ↦ assembledDrift (reference P D).data ((reference P D).input (a+s))
    ((reference P D).pulse (a+s)) ((reference P D).state (a+s)) (.inl (1,0))
  let w := mindRelation ((reference P D).state a) 1 0
  have hi₀ := physicalGlobal_drift_coordinate_integrable (reference P D) (.inl (1,0))
    B.a_nonneg (le_add_of_nonneg_right ht.1)
  have hi : IntervalIntegrable F volume 0 t := by
    simpa only [sub_self,add_sub_cancel_left] using hi₀.comp_add_left a
  have hc : Continuous (rate P.β) := by unfold rate Z0 Z1; fun_prop
  have hir : IntervalIntegrable (fun s ↦ P.m*w*rate P.β s) volume 0 t :=
    (hc.const_mul (P.m*w)).intervalIntegrable 0 t
  have he := physicalGlobal_increment (reference P D) (.inl (1,0)) rfl B.a_nonneg
    (le_add_of_nonneg_right ht.1)
  change mindRelation ((reference P D).state (a+t)) 1 0-
    mindRelation ((reference P D).state a) 1 0=(∫ s in a..(a+t),
      assembledDrift (reference P D).data ((reference P D).input s)
        ((reference P D).pulse s) ((reference P D).state s) (.inl (1,0)))+(0-0) at he
  rw [sub_self,add_zero] at he
  have hs : (∫ s in (0 : ℝ)..t,F s)=∫ s in a..(a+t),
      assembledDrift (reference P D).data ((reference P D).input s)
        ((reference P D).pulse s) ((reference P D).state s) (.inl (1,0)) := by
    dsimp only [F]
    rw [intervalIntegral.integral_comp_add_left
      (fun s : ℝ ↦ assembledDrift (reference P D).data ((reference P D).input s)
        ((reference P D).pulse s) ((reference P D).state s) (.inl (1,0))) a]
    simp only [add_zero]
  have hnet : (∫ s in (0 : ℝ)..t,P.m*w*rate P.β s)=P.m*w*net P.β t := by
    rw [intervalIntegral.integral_const_mul,net_integral]
  rw [he,← hs,← hnet,← intervalIntegral.integral_sub hi hir]
  apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
  have hh : (∫ s in (0 : ℝ)..t,|F s-P.m*w*rate P.β s|) ≤
      ∫ _ in (0 : ℝ)..t,writeError P K d G T := by
    apply intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hi.sub hir).abs intervalIntegrable_const
    intro s hs
    exact B.write_lead ⟨hs.1,hs.2.trans ht.2⟩ hw0
  simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm] using hh

theorem PracticeBounds.block_error {l r : ℝ} (hl : l ∈ Icc (0 : ℝ) T)
    (hr : r ∈ Icc (0 : ℝ) T)
    (hw0 : 0 ≤ mindRelation ((reference P D).state a) 1 0) :
    |mindRelation ((reference P D).state (a+r)) 1 0-
      mindRelation ((reference P D).state (a+l)) 1 0-
      P.m*mindRelation ((reference P D).state a) 1 0*(net P.β r-net P.β l)| ≤
        2*writeError P K d G T*T := by
  let w := mindRelation ((reference P D).state a) 1 0
  have h1 := B.net_error hr hw0
  have h2 := B.net_error hl hw0
  have he : mindRelation ((reference P D).state (a+r)) 1 0-
      mindRelation ((reference P D).state (a+l)) 1 0-P.m*w*(net P.β r-net P.β l)=
      (mindRelation ((reference P D).state (a+r)) 1 0-w-P.m*w*net P.β r)-
      (mindRelation ((reference P D).state (a+l)) 1 0-w-P.m*w*net P.β l) := by ring
  rw [he]
  have hh := (abs_sub _ _).trans (add_le_add h1 h2)
  have hEr := B.error_nonnegative.2.2.2
  have hp := mul_le_mul_of_nonneg_left hl.2 hEr
  have hq := mul_le_mul_of_nonneg_left hr.2 hEr
  nlinarith

end
end MindFormal.A595Carried.Omission

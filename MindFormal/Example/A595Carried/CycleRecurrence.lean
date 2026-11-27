import MindFormal.Example.A595Carried.CycleValues

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def w (b : Fin 2) (t : ℝ) : ℝ := mindValue (reference.state t) 0 b ()

theorem w_continuous (b : Fin 2) : Continuous (w b) := by
  unfold w mindValue
  exact (continuous_apply (.inr (.inr (.inl (0,b,()))))).comp reference.state.continuous

theorem w_increment {a t : ℝ} (ha : 0≤ a) (hat : a≤ t) (b : Fin 2) :
    w b t-w b a=∫ s in a..t,
      (1/10)*reference.data.η b*(reference.input s b/100-(1/5)*w b s) := by
  have h := physicalGlobal_increment reference (.inr (.inr (.inl (0,b,())))) rfl ha hat
  have hd (s : ℝ) : reference.driver s.toNNReal (.inr (.inr (.inl (0,b,()))))=0 := rfl
  rw [hd,hd,sub_self,add_zero] at h
  change w b t-w b a=_ at h
  rw [h]
  apply intervalIntegral.integral_congr_Ioo_of_le hat
  intro s hs
  dsimp only
  rw [reference_value_drift (ha.trans hs.1.le),reference_residual (ha.trans hs.1.le)]
  rfl

/-- The entire first-element path on a native phase, including its two
endpoints, is the scalar exponential obtained from the complete III equation. -/
theorem w_phase (k : ℕ) {t : ℝ} (ht : t∈Icc (k:ℝ) (k+1:ℝ)) :
    w 0 t=(if Even k then (101/20:ℝ) else 5)+
      (w 0 k-(if Even k then (101/20:ℝ) else 5))*Real.exp (-(1/50:ℝ)*(t-k)) := by
  apply linear_step ht.1 (by norm_num) (w 0)
    (fun s ↦ (1/10)*reference.data.η 0*(reference.input s 0/100-(1/5)*w 0 s))
    (w_continuous 0)
  · intro z hz
    exact w_increment ((Nat.cast_nonneg k).trans hz.1) hz.2 0
  · intro s hs
    rw [reference_eta,ite_eq_left rfl,reference_input_phase k ⟨hs.1,hs.2.trans_le ht.2⟩]
    split_ifs <;> norm_num <;> ring

theorem w_phase_endpoint (k : ℕ) :
    w 0 ((k:ℝ)+1)=if Even k then TwoPhase.phase (101/20) (w 0 k)
      else TwoPhase.phase 5 (w 0 k) := by
  rw [w_phase k ⟨by linarith,le_rfl⟩]
  simp only [add_sub_cancel_left,mul_one]
  split_ifs <;> norm_num [TwoPhase.phase,TwoPhase.gamma]

theorem w_pair_step (m : ℕ) :
    w 0 (2*((m+1:ℕ):ℝ))=TwoPhase.phase 5 (TwoPhase.phase (101/20) (w 0 (2*(m:ℝ)))) := by
  have h0 := w_phase_endpoint (2*m)
  have h1 := w_phase_endpoint (2*m+1)
  rw [ite_eq_left (even_two_mul m)] at h0
  rw [ite_eq_right (Nat.not_even_two_mul_add_one m)] at h1
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h0 h1 ⊢
  rw [show (2*((m:ℝ)+1))=(2*(m:ℝ)+1)+1 by ring,h1,h0]

theorem w_even_exact (m : ℕ) :
    w 0 (2*(m:ℝ))=TwoPhase.low+(w 0 0-TwoPhase.low)*TwoPhase.gamma^(2*m) := by
  simpa only [Nat.cast_zero,mul_zero] using
    TwoPhase.recurrence (fun m : ℕ ↦ w 0 (2*(m:ℝ))) w_pair_step m

theorem w_endpoint_limits :
    Tendsto (fun m : ℕ ↦ w 0 (2*(m:ℝ))) atTop (𝓝 TwoPhase.low) ∧
      Tendsto (fun m : ℕ ↦ w 0 (2*(m:ℝ)+1)) atTop (𝓝 TwoPhase.high) := by
  have hodd (m : ℕ) : w 0 (2*(m:ℝ)+1)=TwoPhase.phase (101/20) (w 0 (2*(m:ℝ))) := by
    have h := w_phase_endpoint (2*m)
    rw [ite_eq_left (even_two_mul m)] at h
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
  simpa only [← hodd] using
    TwoPhase.recurrence_limits (fun m : ℕ ↦ w 0 (2*(m:ℝ))) w_pair_step

theorem reference_no_point_limit : ¬∃ z : MindState (Fin 2) 2 Unit Unit,
    Tendsto (fun t : ℝ ↦ reference.state t) atTop (𝓝 z) := by
  rintro ⟨z,hz⟩
  have hvalue := (continuous_apply (.inr (.inr (.inl (0,0,()))))).continuousAt.tendsto.comp hz
  apply TwoPhase.no_point_limit (w 0) (fun m : ℕ ↦ w 0 (2*(m:ℝ))) w_pair_step
    (fun _ ↦ rfl) (fun m ↦ ?_) ⟨_,hvalue⟩
  have h := w_phase_endpoint (2*m)
  rw [ite_eq_left (even_two_mul m)] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

end
end MindFormal.A595Carried.Cycle

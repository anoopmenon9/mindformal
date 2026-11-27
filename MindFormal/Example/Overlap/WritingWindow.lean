import MindFormal.Example.Overlap.PrimeWindow
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Complete signed link-writing estimates on prime and receiver-pulse
windows. Error integration is separate from driver increments so the final
training sum pays the original innovation once, rather than at every stage. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

theorem trace_change (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {s t : ℝ} (i : Fin 18)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hbox : ∀ u ∈ Ioc s t, teachingBox (X.state u)) :
    |mindTrace (X.state t) i ()-mindTrace (X.state s) i ()| ≤ t-s := by
  have he := physicalGlobal_increment X (.inr (.inr (.inr (i,())))) rfl hs hst
  have hd0 (u : ℝ) : X.driver u.toNNReal (.inr (.inr (.inr (i,())))) = 0 :=
    X.driver_trace u.toNNReal i ()
  rw [hd0,hd0,sub_self,add_zero] at he
  change mindTrace (X.state t) i ()-mindTrace (X.state s) i () = _ at he
  rw [he]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := 1) (f := fun u ↦ assembledDrift X.data (X.input u) (X.pulse u) (X.state u)
      (.inr (.inr (.inr (i,()))))) (fun u hu ↦ by
        rw [uIoc_of_le hst] at hu
        rw [Real.norm_eq_abs,hd,complete_trace]
        exact trace_velocity_bound (hbox u hu) i)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst),one_mul] using hi

theorem prime_writer_bound (e : ℝ) {u q : Fin 18 → ℝ} {z : State}
    (hz : teachingBox z) (hu : ∀ i, u i ∈ Icc (0 : ℝ) U0)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (i j : Fin 18) :
    |assembledDrift (mind e).drift u q z (.inl (i,j))| ≤ m*Q := by
  rw [complete_link,abs_mul,abs_of_pos m_pos]
  apply mul_le_mul_of_nonneg_left _ m_pos.le
  have hl : |(1/2)*mindTrace z j ()*u i| ≤ (1/2)*U0 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hz.1.2 j ()),abs_of_nonneg (hu i).1]
    norm_num only [abs_div,abs_one,abs_two]
    nlinarith [mul_le_mul (hz.2.2.1 j) (hu i).2 (hu i).1 (by norm_num : (0 : ℝ) ≤ 1)]
  have hr := remainder_bound (u := u) hz hq i j
  exact (abs_add_le _ _).trans (by dsimp [Q]; linarith)

def pulseRate (B : Bank) (k : Fin 324) (i j : Fin 18) : ℝ :=
  if i = receiver k ∧ j = sender k then B.weight k/h0 else 0

theorem pulse_factor (B : Bank) (k : Fin 324) :
    m*(1/2)*pulseHeight B k = B.weight k/(p*h0) := by
  dsimp [pulseHeight]
  field_simp [m_pos.ne',h0_pos.ne',show p ≠ 0 by norm_num [p]]

/-- One pulse retains both writers and every row. The trace conditions are
the priming conclusion plus the actual D4 change bound, not a held trace. -/
theorem pulse_writer_error (B : Bank) (k : Fin 324) {q : Fin 18 → ℝ} {z : State}
    (hz : teachingBox z) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (hnear : |mindTrace z (sender k) ()-p| ≤ d0+h0)
    (hother : ∀ j, j ≠ sender k → mindTrace z j () ≤ d0+h0) (i j : Fin 18) :
    |assembledDrift (mind noise).drift
      (singleInput (receiver k) (pulseHeight B k)) q z (.inl (i,j))-pulseRate B k i j| ≤
      B.weight k*(d0+h0)/(p*h0)+m*remainder := by
  have hp : 0 < p*h0 := by have := h0_pos; dsimp [p]; positivity
  have hf : 0 ≤ B.weight k/(p*h0) := div_nonneg (B.nonnegative k) hp.le
  have he : 0 ≤ B.weight k*(d0+h0)/(p*h0) := by
    exact div_nonneg (mul_nonneg (B.nonnegative k) (add_nonneg d0_pos.le h0_pos.le)) hp.le
  have hlead : |m*((1/2)*mindTrace z j ()*
      singleInput (receiver k) (pulseHeight B k) i)-pulseRate B k i j| ≤
      B.weight k*(d0+h0)/(p*h0) := by
    by_cases hi : i = receiver k
    · simp only [singleInput,hi,ite_true,pulseRate,true_and]
      have hfactor := pulse_factor B k
      by_cases hj : j = sender k
      · rw [ite_eq_left hj,hj]
        have hring : m*((1/2)*mindTrace z (sender k) ()*pulseHeight B k)-B.weight k/h0 =
            (B.weight k/(p*h0))*(mindTrace z (sender k) ()-p) := by
          calc
            _ = (m*(1/2)*pulseHeight B k)*mindTrace z (sender k) ()-B.weight k/h0 := by ring
            _ = _ := by rw [hfactor]; field_simp [h0_pos.ne',show p ≠ 0 by norm_num [p]]
        rw [hring,abs_mul,abs_of_nonneg hf]
        convert mul_le_mul_of_nonneg_left hnear hf using 1; ring
      · rw [ite_eq_right hj,sub_zero]
        have hring : m*((1/2)*mindTrace z j ()*pulseHeight B k) =
            (B.weight k/(p*h0))*mindTrace z j () := by
          calc
            _ = (m*(1/2)*pulseHeight B k)*mindTrace z j () := by ring
            _ = _ := by rw [hfactor]
        rw [hring,abs_mul,abs_of_nonneg hf,abs_of_nonneg (hz.1.2 j ())]
        convert mul_le_mul_of_nonneg_left (hother j hj) hf using 1; ring
    · simp only [singleInput,mul_zero,pulseRate,hi,false_and,ite_false,sub_zero,abs_zero]
      exact he
  rw [complete_link]
  have hsplit : m*((1/2)*mindTrace z j ()*
      singleInput (receiver k) (pulseHeight B k) i+
      writerRemainder (singleInput (receiver k) (pulseHeight B k)) q z i j)-pulseRate B k i j =
      (m*((1/2)*mindTrace z j ()*singleInput (receiver k) (pulseHeight B k) i)-pulseRate B k i j)+
      m*writerRemainder (singleInput (receiver k) (pulseHeight B k)) q z i j := by ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  apply add_le_add hlead
  rw [abs_mul,abs_of_pos m_pos]
  exact mul_le_mul_of_nonneg_left (remainder_bound hz hq i j) m_pos.le

theorem pulse_trace_control (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {s t : ℝ} (j : Fin 18)
    (hs : 0 ≤ s) (ht : t ∈ Icc s (s+h0))
    (hbox : ∀ u ∈ Ioc s t, teachingBox (X.state u))
    (hnear : |mindTrace (X.state s) j ()-p| < d0)
    (hother : ∀ i, i ≠ j → mindTrace (X.state s) i () < d0/2) :
    |mindTrace (X.state t) j ()-p| ≤ d0+h0 ∧
      ∀ i, i ≠ j → mindTrace (X.state t) i () ≤ d0+h0 := by
  have hh := trace_change X hd j hs ht.1 hbox
  have htri := (abs_sub_le (mindTrace (X.state t) j ()) (mindTrace (X.state s) j ()) p).trans
    (add_le_add hh hnear.le)
  refine ⟨by linarith [ht.2],fun i hij ↦ ?_⟩
  have hi := (abs_le.mp (trace_change X hd i hs ht.1 hbox)).2
  have hr := hother i hij
  linarith [ht.2,d0_pos]

/-- Integrate the full drift discrepancy on any partial receiver pulse.
This has no per-stage Brownian penalty. -/
theorem pulse_integral_error (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (B : Bank) (k : Fin 324) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ∈ Icc s (s+h0))
    (hbox : ∀ u ∈ Ioc s t, teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc s t, X.input u = singleInput (receiver k) (pulseHeight B k))
    (hnear : |mindTrace (X.state s) (sender k) ()-p| < d0)
    (hother : ∀ i, i ≠ sender k → mindTrace (X.state s) i () < d0/2)
    (i j : Fin 18) :
    |∫ u in s..t, assembledDrift X.data (X.input u) (X.pulse u) (X.state u) (.inl (i,j))-
      pulseRate B k i j| ≤ (B.weight k*(d0+h0)/(p*h0)+m*remainder)*(t-s) := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := B.weight k*(d0+h0)/(p*h0)+m*remainder)
    (f := fun u ↦ assembledDrift X.data (X.input u) (X.pulse u) (X.state u) (.inl (i,j))-
      pulseRate B k i j) (fun u hu ↦ by
        rw [uIoc_of_le ht.1] at hu
        have htr := pulse_trace_control X hd (sender k) hs ⟨hu.1.le,hu.2.trans ht.2⟩
          (fun v hv ↦ hbox v ⟨hv.1,hv.2.trans hu.2⟩) hnear hother
        rw [Real.norm_eq_abs,hd,hin u hu]
        exact pulse_writer_error B k (hbox u hu) (pulse_interval X u) htr.1 htr.2 i j)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] using hi

end
end MindFormal.OverlapSource

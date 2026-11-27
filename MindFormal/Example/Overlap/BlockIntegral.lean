import MindFormal.Example.Overlap.PartialBank
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Stage integrals of the complete source II writer. The source Brownian
increment is intentionally absent here and is added once after summation. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory

def writingIntegral (X : PhysicalGlobalData 18 1 Unit Unit) (l : Fin 324) (s t : ℝ) : ℝ :=
  ∫ u in s..t, assembledDrift X.data (X.input u) (X.pulse u) (X.state u)
    (.inl (receiver l,sender l))

theorem writing_integral_add (X : PhysicalGlobalData 18 1 Unit Unit) (l : Fin 324)
    {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htu : t ≤ u) :
    writingIntegral X l s u = writingIntegral X l s t+writingIntegral X l t u := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    (physicalGlobal_drift_coordinate_integrable X _ hs hst)
    (physicalGlobal_drift_coordinate_integrable X _ (hs.trans hst) htu)).symm

theorem bounded_input_integral (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {s t : ℝ} (l : Fin 324)
    (hst : s ≤ t) (hbox : ∀ u ∈ Ioc s t, teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc s t, ∀ i, X.input u i ∈ Icc (0 : ℝ) U0) :
    |writingIntegral X l s t| ≤ m*Q*(t-s) := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := m*Q) (f := fun u ↦ assembledDrift X.data (X.input u) (X.pulse u) (X.state u)
      (.inl (receiver l,sender l))) (fun u hu ↦ by
        rw [uIoc_of_le hst] at hu
        rw [Real.norm_eq_abs,hd]
        exact prime_writer_bound _ (hbox u hu) (hin u hu) (pulse_interval X u) _ _)
  simpa only [writingIntegral,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] using hi

theorem pulse_integral_approx (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (B : Bank) (k l : Fin 324) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ∈ Icc s (s+h0))
    (hbox : ∀ u ∈ Ioc s t, teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc s t, X.input u = singleInput (receiver k) (pulseHeight B k))
    (hnear : |mindTrace (X.state s) (sender k) ()-p| < d0)
    (hother : ∀ i, i ≠ sender k → mindTrace (X.state s) i () < d0/2) :
    |writingIntegral X l s t-edgeWeight B k l*((t-s)/h0)| ≤
      B.weight k*(d0+h0)/p+m*Q*(t-s) := by
  have hh := pulse_integral_error X hd B k hs ht hbox hin hnear hother (receiver l) (sender l)
  rw [intervalIntegral.integral_sub (physicalGlobal_drift_coordinate_integrable X _ hs ht.1)
    intervalIntegrable_const,intervalIntegral.integral_const,pulse_rate_eq] at hh
  have he : (t-s) • (edgeWeight B k l/h0) = edgeWeight B k l*((t-s)/h0) := by
    simp only [smul_eq_mul]
    ring
  change |writingIntegral X l s t-(t-s) • (edgeWeight B k l/h0)| ≤ _ at hh
  rw [he] at hh
  apply hh.trans
  have hp : 0 < p*h0 := by have := h0_pos; norm_num [p]; positivity
  have hA : 0 ≤ B.weight k*(d0+h0)/(p*h0) :=
    div_nonneg (mul_nonneg (B.nonnegative k) (add_nonneg d0_pos.le h0_pos.le)) hp.le
  have htime : t-s ≤ h0 := by linarith [ht.2]
  have hb := mul_le_mul_of_nonneg_left htime hA
  have hc : B.weight k*(d0+h0)/(p*h0)*h0 = B.weight k*(d0+h0)/p := by
    field_simp [h0_pos.ne',show p ≠ 0 by norm_num [p]]
  rw [hc] at hb
  have hRQ : remainder ≤ Q := by dsimp [Q]; linarith [U0_pos]
  have hR := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRQ m_pos.le) (sub_nonneg.mpr ht.1)
  nlinarith

def edgePartial (B : Bank) (k : Fin 324) (τ : ℝ) (l : Fin 324) : ℝ :=
  if τ ≤ L then 0 else edgeWeight B k l*((τ-L)/h0)

/-- Any partial first prime/pulse block, with its actual entering state.
The complete prime is proved before its receiver pulse is used. -/
theorem first_block_integral (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (B : Bank) (k l : Fin 324)
    (ks : List (Fin 324)) {T s t : ℝ}
    (hξ : DriverBound X T) (hs : 0 ≤ s) (ht : t ∈ Icc s (s+L+h0)) (htT : t ≤ T)
    (hbox : ∀ u ∈ Icc s t, teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc s t, X.input u = calendarInput (program B (k::ks)) (u-s)) :
    |writingIntegral X l s t-edgePartial B k (t-s) l| ≤
      B.weight k*(d0+h0)/p+m*Q*(t-s) := by
  have herr : 0 ≤ B.weight k*(d0+h0)/p := by
    exact div_nonneg (mul_nonneg (B.nonnegative k) (add_nonneg d0_pos.le h0_pos.le))
      (by norm_num [p])
  have hsingle (j : Fin 18) (i : Fin 18) : singleInput j U0 i ∈ Icc (0 : ℝ) U0 := by
    dsimp [singleInput]
    split_ifs
    · exact ⟨U0_pos.le,le_rfl⟩
    · exact ⟨le_rfl,U0_pos.le⟩
  have hprime (u : ℝ) (hu : u ∈ Ioc s (min t (s+L))) :
      X.input u = singleInput (sender k) U0 := by
    rw [hin u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩]
    exact program_prime B k ks (by have := hu.2.trans (min_le_right _ _); linarith)
  by_cases hτ : t-s ≤ L
  · have hh := bounded_input_integral X hd l ht.1
      (fun u hu ↦ hbox u ⟨hu.1.le,hu.2⟩)
      (fun u hu i ↦ by
        have hmu : min t (s+L) = t := min_eq_left (by linarith)
        rw [hprime u (by simpa only [hmu] using hu)]
        exact hsingle _ i)
    simp only [edgePartial,ite_eq_left hτ,sub_zero]
    linarith
  · have hst : s+L ≤ t := by linarith
    have hpbox (u : ℝ) (hu : u ∈ Icc s (s+L)) := hbox u ⟨hu.1,hu.2.trans hst⟩
    have hpin (u : ℝ) (hu : u ∈ Ioc s (s+L)) : X.input u = singleInput (sender k) U0 :=
      hprime u (by simpa only [min_eq_right hst] using hu)
    have htr := prime_trace_end X hd (sender k) hξ hs (hst.trans htT)
      (hpbox s ⟨le_rfl,by linarith [L_pos]⟩)
      (fun u hu ↦ hpbox u ⟨hu.1.le,hu.2⟩) hpin
    have hpint := bounded_input_integral X hd l (by linarith [L_pos] : s ≤ s+L)
      (fun u hu ↦ hpbox u ⟨hu.1.le,hu.2⟩) (fun u hu i ↦ by rw [hpin u hu]; exact hsingle _ i)
    have ht' : t ∈ Icc (s+L) (s+L+h0) := ⟨hst,ht.2⟩
    have hpulse (u : ℝ) (hu : u ∈ Ioc (s+L) t) :
        X.input u = singleInput (receiver k) (pulseHeight B k) := by
      rw [hin u ⟨by linarith [hu.1,L_pos],hu.2⟩]
      exact program_pulse B k ks ⟨by linarith [hu.1],by linarith [hu.2,ht.2]⟩
    have hpu := pulse_integral_approx X hd B k l (by linarith [L_pos] : 0 ≤ s+L) ht'
      (fun u hu ↦ hbox u ⟨by linarith [hu.1,L_pos],hu.2⟩) hpulse htr.1 htr.2
    rw [writing_integral_add X l hs (by linarith [L_pos]) hst]
    have heq : writingIntegral X l s (s+L)+writingIntegral X l (s+L) t-
        edgePartial B k (t-s) l = writingIntegral X l s (s+L)+
        (writingIntegral X l (s+L) t-edgeWeight B k l*((t-(s+L))/h0)) := by
      simp only [edgePartial,ite_eq_right hτ]
      ring
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add hpint hpu).trans (by ring_nf; rfl))

end
end MindFormal.OverlapSource

import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Chapters.Ch08.ValueCurves
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Constant-delivery, held-presence comparisons, with arbitrary entering banks.
These are consequences of the existing III comparison, not native training schedules. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ValuePlateaux
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]
  {I : EquationInstance N n T Λ J} {a : T}

theorem constant (C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (F : Fin N → ℝ) (b : Fin n) {t K : ℝ} (ht : 0 ≤ t)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (h_presence_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hΩ : ∑ j, F j ^ 2 ≠ 0) (hη : I.η b ≠ 0) (hτ : I.τ a ≠ 0)
    (h_delivery : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K) :
    let Ω := ∑ j, F j ^ 2
    let γ := I.η b * Ω / I.τ a
    C.forecast F b t = I.τ a*K + (C.forecast F b 0-I.τ a*K)*Real.exp (-γ*t) ∧
    (∀ i, mindValue (C.path t) i b a = mindValue (C.path 0) i b a -
      F i*(C.forecast F b 0-I.τ a*K)/Ω*(1-Real.exp (-γ*t))) ∧
    assembledResidual I.drift (C.input t) (C.path t) a b =
      -(C.forecast F b 0-I.τ a*K)/I.τ a*Real.exp (-γ*t) := by
  intro Ω γ
  have hi : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t :=
    (intervalIntegrable_const (c := K)).congr fun w hw ↦ by
      rw [uIoc_of_le ht] at hw
      exact (h_delivery w ⟨hw.1.le,hw.2⟩).symm
  obtain ⟨hv,hp⟩ := C.held hk F b ht h_presence h_presence_rate hΩ hi
  have hγ : γ ≠ 0 := div_ne_zero (mul_ne_zero hη hΩ) hτ
  have hint : (∫ w in (0:ℝ)..t,
      Real.exp (-γ*(t-w))*I.drift.reward (C.input w) b) =
      K*((1-Real.exp (-γ*t))/γ) := by
    rw [show (∫ w in (0:ℝ)..t,
      Real.exp (-γ*(t-w))*I.drift.reward (C.input w) b) =
      ∫ w in (0:ℝ)..t, K*Real.exp (-γ*(t-w)) from
      intervalIntegral.integral_congr (fun w hw ↦ by
        rw [uIcc_of_le ht] at hw
        rw [h_delivery w hw, mul_comm]), intervalIntegral.integral_const_mul,
      integral_exp_decay hγ]
  have hp' : C.forecast F b t =
      I.τ a*K + (C.forecast F b 0-I.τ a*K)*Real.exp (-γ*t) := by
    rw [hint] at hp
    rw [hp]
    dsimp only [γ,Ω]
    field_simp [hη,hτ,hΩ]
    ring
  refine ⟨hp',fun i ↦ ?_,?_⟩
  · rw [hv i,hp']
    ring
  · simp only [assembledResidual]
    rw [h_delivery t ⟨ht,le_rfl⟩]
    have hsum : (∑ j, (assembledPresenceRate I.drift (C.path t) j -
        I.presence (mindTrace (C.path t) j)/I.τ a)*mindValue (C.path t) j b a) =
        -C.forecast F b t/I.τ a := by
      rw [neg_div, ValueComparison.forecast, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [h_presence_rate t ⟨ht,le_rfl⟩ j,h_presence t ⟨ht,le_rfl⟩ j]
        ring
    change K + (∑ j, (assembledPresenceRate I.drift (C.path t) j -
      I.presence (mindTrace (C.path t) j)/I.τ a)*mindValue (C.path t) j b a) = _
    rw [hsum,hp']
    field_simp [hτ]
    ring

theorem zero (C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (F : Fin N → ℝ) (b : Fin n) {t K : ℝ} (ht : 0 ≤ t)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (h_presence_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hΩ : ∑ j, F j ^ 2 ≠ 0) (hη : I.η b ≠ 0) (hτ : I.τ a ≠ 0)
    (h_delivery : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K)
    (entering : ∀ j, mindValue (C.path 0) j b a = 0) :
    (∀ i, mindValue (C.path t) i b a =
      I.τ a*F i*K/(∑ j, F j^2)*(1-Real.exp (-(I.η b*(∑ j,F j^2)/I.τ a)*t))) ∧
    assembledResidual I.drift (C.input t) (C.path t) a b =
      K*Real.exp (-(I.η b*(∑ j,F j^2)/I.τ a)*t) := by
  obtain ⟨_,hv,hd⟩ := constant C hk F b ht h_presence h_presence_rate hΩ hη hτ h_delivery
  have hzero : C.forecast F b 0 = 0 := by simp [ValueComparison.forecast,entering]
  refine ⟨fun i ↦ ?_,?_⟩
  · rw [hv i,hzero,entering i]
    ring
  · rw [hd,hzero]
    field_simp
    ring

/-- The VI6.3/4 algebra includes the entering drawing offset, instead of
quietly matching the two preparations. -/
theorem calibrated {P Q A D delta η τ t K : ℝ}
    (calibration : P*D = τ*K) :
    let e := Real.exp (-(η*(P^2+Q^2)/τ)*t)
    D-((D+delta)-P*(P*(D+delta)+Q*A-τ*K)/(P^2+Q^2)*(1-e)) =
      -delta + P*(P*delta+Q*A)/(P^2+Q^2)*(1-e) := by
  intro e
  rw [mul_add,calibration]
  ring

theorem two_sum {d h : Fin N} (hdh : d ≠ h) (f : Fin N → ℝ)
    (outside : ∀ j, j ≠ d → j ≠ h → f j = 0) : ∑ j, f j = f d+f h := by
  calc
    _ = ∑ j ∈ ({d,h} : Finset (Fin N)), f j :=
      (Finset.sum_subset (by simp) (fun j _ hj ↦ outside j
        (fun hd ↦ hj (by simp [hd])) (fun hh ↦ hj (by simp [hh])))).symm
    _ = _ := by simp [hdh]

/-- VI6.2 with the complete pattern supported on drawing and award. -/
theorem two (C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (d h : Fin N) (hdh : d ≠ h) {P Q t K : ℝ} (ht : 0 ≤ t)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) =
      (if j=d then P else if j=h then Q else 0))
    (h_presence_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (b : Fin n) (hΩ : P^2+Q^2 ≠ 0) (hη : I.η b ≠ 0) (hτ : I.τ a ≠ 0)
    (h_delivery : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K) :
    let Z := P*mindValue (C.path 0) d b a+Q*mindValue (C.path 0) h b a-I.τ a*K
    let e := Real.exp (-(I.η b*(P^2+Q^2)/I.τ a)*t)
    mindValue (C.path t) d b a = mindValue (C.path 0) d b a-P*Z/(P^2+Q^2)*(1-e) ∧
    mindValue (C.path t) h b a = mindValue (C.path 0) h b a-Q*Z/(P^2+Q^2)*(1-e) ∧
    assembledResidual I.drift (C.input t) (C.path t) a b = -Z/I.τ a*e := by
  classical
  intro Z e
  let F : Fin N → ℝ := fun j ↦ if j=d then P else if j=h then Q else 0
  have hsum : ∑ j, F j^2 = P^2+Q^2 := by
    rw [two_sum hdh _ (fun j hjd hjh ↦ by simp [F,hjd,hjh])]
    simp [F,hdh.symm]
  have hstart : C.forecast F b 0 =
      P*mindValue (C.path 0) d b a+Q*mindValue (C.path 0) h b a := by
    unfold ValueComparison.forecast
    rw [two_sum hdh _ (fun j hjd hjh ↦ by simp [F,hjd,hjh])]
    simp [F,hdh.symm]
  obtain ⟨_,hv,hr⟩ := constant C hk F b ht h_presence h_presence_rate
    (by simpa [hsum] using hΩ) hη hτ h_delivery
  rw [hsum,hstart] at hv hr
  exact ⟨by simpa [F,Z,e] using hv d,by simpa [F,Z,e,hdh.symm] using hv h,hr⟩

/-- Calibration does not freeze the award bank: its positive retained
portion is explicit, and its decrease is strict when Q and elapsed time are positive. -/
theorem retained {P Q A D τ K η t : ℝ} (hP : 0 < P) (_hQ : 0 ≤ Q)
    (hA : 0 < A) (hη : 0 < η) (hτ : 0 < τ) (_ht : 0 ≤ t)
    (calibration : P*D = τ*K) :
    let e := Real.exp (-(η*(P^2+Q^2)/τ)*t)
    let award := A-Q*(P*D+Q*A-τ*K)/(P^2+Q^2)*(1-e)
    let drawing := D-P*(P*D+Q*A-τ*K)/(P^2+Q^2)*(1-e)
    D-drawing = P*Q*A/(P^2+Q^2)*(1-e) ∧
    award = A*(P^2/(P^2+Q^2)+Q^2/(P^2+Q^2)*e) ∧ 0 < award ∧
    (0 < Q → 0 < t → award < A) := by
  intro e award drawing
  have hΩ : 0 < P^2+Q^2 := by positivity
  have he : 0 < e := Real.exp_pos _
  have ha : award = A*(P^2/(P^2+Q^2)+Q^2/(P^2+Q^2)*e) := by
    dsimp only [award]
    rw [calibration]
    field_simp
    ring
  refine ⟨?_,ha,?_,?_⟩
  · dsimp only [drawing]
    rw [calibration]
    ring
  · rw [ha]
    positivity
  · intro hQ' ht'
    have hel : e < 1 := Real.exp_lt_one_iff.mpr (by
      have hp := mul_pos (div_pos (mul_pos hη hΩ) hτ) ht'
      linarith)
    dsimp only [award]
    rw [calibration]
    have hcor : 0 < Q*(Q*A)/(P^2+Q^2)*(1-e) :=
      mul_pos (div_pos (mul_pos hQ' (mul_pos hQ' hA)) hΩ) (sub_pos.mpr hel)
    rw [show τ*K+Q*A-τ*K=Q*A by ring]
    linarith

/-- The matched comparison bank is solved, not assumed stationary. Summing
the elementwise losses preserves every element's own learning rate. -/
theorem projected (E C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (d h : Fin N) (hdh : d ≠ h) (ell K : Fin n → ℝ) {P Q t : ℝ} (ht : 0 ≤ t)
    (hP : P ≠ 0) (hΩ : P^2+Q^2 ≠ 0) (hη : ∀ b, I.η b ≠ 0) (hτ : I.τ a ≠ 0)
    (h_presence_E : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (E.path w) j) =
      (if j=d then P else if j=h then Q else 0))
    (h_presence_C : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) =
      (if j=d then P else if j=h then 0 else 0))
    (h_rate_E : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (E.path w) j = 0)
    (h_rate_C : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (h_delivery_E : ∀ w ∈ Icc 0 t, ∀ b, I.drift.reward (E.input w) b = K b)
    (h_delivery_C : ∀ w ∈ Icc 0 t, ∀ b, I.drift.reward (C.input w) b = K b)
    (entering : ∀ b, mindValue (E.path 0) d b a=mindValue (C.path 0) d b a)
    (calibration : ∀ b, P*mindValue (C.path 0) d b a=I.τ a*K b) :
    (∀ b, mindValue (C.path t) d b a=mindValue (C.path 0) d b a) ∧
    (∑ b, ell b*mindValue (C.path t) d b a)-
        (∑ b, ell b*mindValue (E.path t) d b a)=
      ∑ b, ell b*(P*Q*mindValue (E.path 0) h b a/(P^2+Q^2)*
        (1-Real.exp (-(I.η b*(P^2+Q^2)/I.τ a)*t))) := by
  have hc (b : Fin n) : mindValue (C.path t) d b a=mindValue (C.path 0) d b a := by
    obtain ⟨hd,_,_⟩ := two C hk d h hdh (Q := 0) ht h_presence_C h_rate_C b
      (by simpa using pow_ne_zero 2 hP) (hη b) hτ (fun w hw ↦ h_delivery_C w hw b)
    simpa [calibration b] using hd
  refine ⟨hc,?_⟩
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨hd,_,_⟩ := two E hk d h hdh ht h_presence_E h_rate_E b hΩ (hη b) hτ
    (fun w hw ↦ h_delivery_E w hw b)
  rw [hc b,hd,entering b,calibration b]
  ring

end ValuePlateaux
end
end MindFormal

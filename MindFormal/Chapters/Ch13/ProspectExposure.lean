import MindFormal.Chapters.Ch13.ProspectCurves
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set

def exposureWeight (p C1 C0 : ℝ) : ℝ := p*C1/(p*C1+(1-p)*C0)

theorem exposure_difference (p C1 C0 : ℝ) (hd : 0 < p*C1+(1-p)*C0) :
    exposureWeight p C1 C0-p = p*(1-p)*(C1-C0)/(p*C1+(1-p)*C0) := by
  dsimp [exposureWeight]
  field_simp
  ring

theorem exposure_tests {p C1 C0 : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hd : 0 < p*C1+(1-p)*C0) :
    (p < exposureWeight p C1 C0 ↔ C0 < C1) ∧
    (exposureWeight p C1 C0 < p ↔ C1 < C0) ∧
    (exposureWeight p C1 C0 = p ↔ C1 = C0) := by
  have hprod : 0 < p*(1-p) := mul_pos hp (by linarith)
  have he := exposure_difference p C1 C0 hd
  constructor
  · rw [← sub_pos, he, div_pos_iff_of_pos_right hd,
      mul_pos_iff_of_pos_left hprod, sub_pos]
  constructor
  · rw [← sub_neg, he, div_lt_iff₀ hd, zero_mul]
    simpa only [mul_zero, sub_neg] using (mul_lt_mul_iff_right₀ hprod :
      p*(1-p)*(C1-C0) < p*(1-p)*0 ↔ C1-C0 < 0)
  · rw [← sub_eq_zero, he, div_eq_zero_iff, or_iff_left hd.ne',
      mul_eq_zero, or_iff_right hprod.ne', sub_eq_zero]

def weightDenom (d J g p : ℝ) : ℝ := d*(J-g*(d+1))+(2*J-g)*p*(1-p)
def weight (d J g p : ℝ) : ℝ := p*(J-g*(d+p))*(d+1-p)/weightDenom d J g p
def weightSlope (d J g p : ℝ) : ℝ :=
  (d*(J-g*(d+1))-g*p*(1-p))/weightDenom d J g p +
  J*(d*(J-g*(d+1)))*(2*p-1)^2/(weightDenom d J g p)^2

theorem weight_denom_pos {d J g p : ℝ} (hg : 0 < g) (hJ : 0 < J) (hJd : J < d)
    (hfloor : g*(d+1) < J) (hp : p ∈ Icc 0 1) : 0 < weightDenom d J g p := by
  have hd : 0 < d := hJ.trans hJd
  have hJg : g < J := by nlinarith [mul_pos hg hd]
  have hA : 0 < d*(J-g*(d+1)) := mul_pos hd (sub_pos.mpr hfloor)
  dsimp [weightDenom]
  nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2),
    mul_nonneg (by linarith : 0 ≤ 2*J-g) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))]

theorem weight_from_exposure {d J g p : ℝ} (hd : 0 < d)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hden : weightDenom d J g p ≠ 0) :
    exposureWeight p (J/(d+p)-g) (J/(d+1-p)-g) = weight d J g p := by
  have hd1 : d+p ≠ 0 := by positivity
  have hd0 : d+1-p ≠ 0 := by linarith
  have he : p*(J/(d+p)-g)+(1-p)*(J/(d+1-p)-g) =
      weightDenom d J g p/((d+p)*(d+1-p)) := by
    dsimp [weightDenom]
    field_simp
    ring
  dsimp [exposureWeight, weight]
  rw [he]
  field_simp

theorem weight_difference {d J g p : ℝ} (hd : weightDenom d J g p ≠ 0) :
    weight d J g p-p = J*p*(1-p)*(1-2*p)/weightDenom d J g p := by
  dsimp [weight]
  apply (eq_div_iff hd).mpr
  rw [sub_mul, div_mul_cancel₀ _ hd]
  dsimp [weightDenom]
  ring

set_option maxRecDepth 8192 in
theorem weight_derivative (d J g p : ℝ) (hd : weightDenom d J g p ≠ 0) :
    HasDerivAt (weight d J g) (weightSlope d J g p) p := by
  have hn := (((hasDerivAt_id p).mul
    ((hasDerivAt_const p J).sub (((hasDerivAt_id p).const_add d).const_mul g))).mul
    ((hasDerivAt_const p (d+1)).sub (hasDerivAt_id p)))
  have hh := (((hasDerivAt_id p).const_mul (2*J-g)).mul
    ((hasDerivAt_const p 1).sub (hasDerivAt_id p))).const_add (d*(J-g*(d+1)))
  convert hn.div hh hd using 1
  · rfl
  · change weightSlope d J g p =
      (((1*(J-g*(d+p))+p*(0-g*1))*(d+1-p)+p*(J-g*(d+p))*(0-1))*
        weightDenom d J g p - p*(J-g*(d+p))*(d+1-p)*
        ((2*J-g)*1*(1-p)+(2*J-g)*p*(0-1))) / (weightDenom d J g p)^2
    dsimp only [weightSlope]
    field_simp [hd]
    dsimp [weightDenom]
    ring

theorem weight_properties {d J g : ℝ} (hg : 0 < g) (hJ : 0 < J) (hJd : J < d)
    (hfloor : g*(d+1) < J) (hstrong : g/4 < d*(J-g*(d+1))) :
    StrictMonoOn (weight d J g) (Icc 0 1) ∧ weight d J g 0 = 0 ∧ weight d J g 1 = 1 ∧
    (∀ p ∈ Icc 0 1, weight d J g (1-p) = 1-weight d J g p) ∧
    (∀ p ∈ Ioo 0 (1/2), p < weight d J g p) ∧
    (∀ p ∈ Ioo (1/2) 1, weight d J g p < p) := by
  have hd (p : ℝ) (hp : p ∈ Icc 0 1) := weight_denom_pos hg hJ hJd hfloor hp
  have hc : ContinuousOn (weight d J g) (Icc 0 1) := by
    intro p hp
    exact (weight_derivative d J g p (hd p hp).ne').continuousAt.continuousWithinAt
  have hm : StrictMonoOn (weight d J g) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc
    intro p hp
    rw [interior_Icc] at hp
    have hp' : p ∈ Icc 0 1 := ⟨hp.1.le,hp.2.le⟩
    rw [(weight_derivative d J g p (hd p hp').ne').deriv]
    have hquad : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
    have hnum : 0 < d*(J-g*(d+1))-g*p*(1-p) := by nlinarith
    have hA : 0 < d*(J-g*(d+1)) := by linarith
    exact add_pos_of_pos_of_nonneg (div_pos hnum (hd p hp'))
      (div_nonneg (by positivity) (sq_nonneg _))
  refine ⟨hm, by simp [weight], ?_, ?_, ?_, ?_⟩
  · have hA : d*(J-g*(d+1)) ≠ 0 := by
      have := hd 0 (by simp); simpa [weightDenom] using this.ne'
    dsimp [weight,weightDenom]
    simp only [mul_one, sub_self, mul_zero, add_zero]
    apply (div_eq_one_iff_eq hA).mpr
    ring
  · intro p hp
    have hp' : 1-p ∈ Icc 0 1 := ⟨by linarith [hp.2],by linarith [hp.1]⟩
    have he : weightDenom d J g (1-p) = weightDenom d J g p := by dsimp [weightDenom]; ring
    dsimp [weight]
    rw [he]
    apply (div_eq_iff (hd p hp).ne').mpr
    conv_rhs => rw [sub_mul, one_mul, div_mul_cancel₀ _ (hd p hp).ne']
    dsimp [weightDenom]
    ring
  · intro p hp
    rw [← sub_pos, weight_difference (hd p ⟨hp.1.le,by linarith [hp.2]⟩).ne']
    exact div_pos
      (mul_pos (mul_pos (mul_pos hJ hp.1) (by linarith [hp.2])) (by linarith [hp.2]))
      (hd p ⟨hp.1.le,by linarith [hp.2]⟩)
  · intro p hp
    rw [← sub_neg, weight_difference (hd p ⟨by linarith [hp.1],hp.2.le⟩).ne']
    apply div_neg_of_neg_of_pos _ (hd p ⟨by linarith [hp.1],hp.2.le⟩)
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hJ (by linarith [hp.1]))
      (by linarith [hp.2]))
      (by linarith [hp.1])


variable {N n : ℕ} {T Λ K : Type*} [Fintype Λ]

def settledExposure (I : EquationInstance N n T Λ K)
    (s : Bool → ℝ → MindState (Fin N) n T Λ) (code : Fin N) (p : ℝ) : ℝ :=
  exposureWeight p (I.presence (mindTrace (s true p) code))
    (I.presence (mindTrace (s false p) code))

/-- PT1.9 on the actual complete fields of the named settled comparison.
The two episodic presences are computed from the shared pool, not supplied
as the desired weight curve. No stationary mean or noisy path is asserted. -/
theorem settled_weights (I : EquationInstance N n T Λ K)
    (u q : Bool → ℝ → Fin N → ℝ) (s : Bool → ℝ → MindState (Fin N) n T Λ)
    (code : Fin N) (A d J : ℝ) (hA : 0 < A) (hJ : 0 < J) (hJd : J < d)
    (hfloor : I.activity.g*(d+1)<J)
    (hstrong : I.activity.g/4<d*(J-I.activity.g*(d+1)))
    (h_load : ∀ side p, p ∈ Icc 0 1 →
      assembledInputs I.drift (u side p) (q side p) (s side p) code=A*J ∧
      pool I.activity.σ (assembledInputs I.drift (u side p) (q side p) (s side p))=
        A*(d+(if side then p else 1-p)))
    (h_presence : ∀ side p, p ∈ Icc 0 1 →
      I.presence (mindTrace (s side p) code)=normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift (u side p) (q side p) (s side p)) code) :
    (∀ p ∈ Icc 0 1, settledExposure I s code p=weight d J I.activity.g p) ∧
    StrictMonoOn (settledExposure I s code) (Icc 0 1) ∧
    settledExposure I s code 0=0 ∧ settledExposure I s code 1=1 ∧
    (∀ p ∈ Icc 0 1, settledExposure I s code (1-p)=1-settledExposure I s code p) ∧
    (∀ p ∈ Ioo 0 (1/2), p<settledExposure I s code p) ∧
    (∀ p ∈ Ioo (1/2) 1, settledExposure I s code p<p) := by
  have hd : 0 < d := hJ.trans hJd
  have hc (side : Bool) (p : ℝ) (hp : p ∈ Icc 0 1) :
      I.presence (mindTrace (s side p) code)=J/(d+(if side then p else 1-p))-I.activity.g := by
    have hfreq : (if side then p else 1-p) ∈ Icc (0:ℝ) 1 := by
      cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · exact ⟨by linarith [hp.2],by linarith [hp.1]⟩
      · exact hp
    have hden : 0 < d+(if side then p else 1-p) := by linarith [hfreq.1]
    have hpos : 0 < J/(d+(if side then p else 1-p))-I.activity.g := by
      rw [sub_pos,lt_div_iff₀ hden]
      nlinarith [I.activity.g_pos,hfreq.2]
    rw [h_presence side p hp]
    unfold normalizedTarget
    rw [(h_load side p hp).1,(h_load side p hp).2]
    rw [mul_div_mul_left _ _ hA.ne',max_eq_left hpos.le]
  have he (p : ℝ) (hp : p ∈ Icc 0 1) :
      settledExposure I s code p=weight d J I.activity.g p := by
    unfold settledExposure
    rw [hc true p hp,hc false p hp]
    simp only [ite_true,Bool.false_eq_true,ite_false]
    convert weight_from_exposure hd hp.1 hp.2
      (weight_denom_pos I.activity.g_pos hJ hJd hfloor hp).ne' using 1
    congr 2
    ring
  obtain ⟨hm,h0,h1,hs,ho,hu⟩ :=
    weight_properties I.activity.g_pos hJ hJd hfloor hstrong
  refine ⟨he,fun p hp q hq hpq ↦ ?_,?_,?_,?_,?_,?_⟩
  · rw [he p hp,he q hq]; exact hm hp hq hpq
  · rw [he 0 (by simp),h0]
  · rw [he 1 (by simp),h1]
  · intro p hp
    rw [he (1-p) ⟨by linarith [hp.2],by linarith [hp.1]⟩,he p hp,hs p hp]
  · intro p hp
    rw [he p ⟨hp.1.le,by linarith [hp.2]⟩]; exact ho p hp
  · intro p hp
    rw [he p ⟨by linarith [hp.1],hp.2.le⟩]; exact hu p hp

end
end MindFormal.Prospect

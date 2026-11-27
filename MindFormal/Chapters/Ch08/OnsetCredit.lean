import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Chapters.Ch08.ValueCurves
import MindFormal.Chapters.Ch04.ValueWrites
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Cue-onset expression with continuing III learning, VI4.2b. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
namespace OnsetCredit

def presence (Tc nu t : ℝ) := Tc*(1-(1+nu*t)*Real.exp (-nu*t))
def velocity (Tc nu t : ℝ) := Tc*nu^2*t*Real.exp (-nu*t)
def squareIntegral (Tc nu t : ℝ) := Tc^2*(t-11/(4*nu)+
  2*(2+nu*t)*Real.exp (-nu*t)/nu-
  (2*nu^2*t^2+6*nu*t+5)*Real.exp (-2*nu*t)/(4*nu))

theorem presence_deriv (Tc nu t : ℝ) : HasDerivAt (presence Tc nu) (velocity Tc nu t) t := by
  have h1 := ((hasDerivAt_id t).const_mul (-nu)).exp
  have h2 := ((hasDerivAt_id t).const_mul nu).const_add 1
  convert ((h2.mul h1).const_sub 1).const_mul Tc using 1
  · funext s
    dsimp [presence]
  · dsimp only [velocity,id_eq]
    ring

theorem squareIntegral_deriv (Tc : ℝ) {nu : ℝ} (hnu : nu ≠ 0) (t : ℝ) :
    HasDerivAt (squareIntegral Tc nu) ((presence Tc nu t)^2) t := by
  have h1 := ((hasDerivAt_id t).const_mul (-nu)).exp
  have h2 := ((hasDerivAt_id t).const_mul (-2*nu)).exp
  have hp := (((hasDerivAt_pow 2 t).const_mul (2*nu^2)).add
    ((hasDerivAt_id t).const_mul (6*nu))).add_const 5
  have hq := ((hasDerivAt_id t).const_mul nu).const_add 2
  convert (((((hasDerivAt_id t).sub_const (11/(4*nu))).add
    (((hq.const_mul 2).mul h1).div_const nu)).sub
    ((hp.mul h2).div_const (4*nu))).const_mul (Tc^2)) using 1
  · funext s
    rfl
  · dsimp only [presence,id_eq,Pi.add_apply]
    rw [show -2*nu*t = -nu*t + -nu*t by ring,Real.exp_add]
    field_simp [hnu]
    ring

theorem squareIntegral_zero (Tc : ℝ) {nu : ℝ} (hnu : nu ≠ 0) :
    squareIntegral Tc nu 0 = 0 := by
  simp only [squareIntegral,mul_zero,Real.exp_zero,add_zero,zero_add,pow_two,mul_one]
  field_simp
  ring

theorem exponent_integral (Tc eta tau : ℝ) {nu : ℝ} (hnu : nu ≠ 0) (t : ℝ) :
    (∫ s in (0:ℝ)..t, eta*presence Tc nu s*(velocity Tc nu s-presence Tc nu s/tau)) =
      eta*(presence Tc nu t)^2/2-eta*squareIntegral Tc nu t/tau := by
  have hd (s : ℝ) : HasDerivAt
      (fun s ↦ eta*(presence Tc nu s)^2/2-eta*squareIntegral Tc nu s/tau)
      (eta*presence Tc nu s*(velocity Tc nu s-presence Tc nu s/tau)) s := by
    convert (((presence_deriv Tc nu s).pow 2).const_mul eta).div_const 2 |>.sub
      ((squareIntegral_deriv Tc hnu s).const_mul eta |>.div_const tau) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (Continuous.intervalIntegrable (by unfold presence velocity; fun_prop) _ _),
    squareIntegral_zero Tc hnu]
  simp [presence]

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- Constant complete target and zero entering activity/trace solve I and
D4; the presence profile is a derived comparison, not a presentation label. -/
theorem onset (C : LearningRun Ω N n T Λ J noise) (z : Ω) (i : Fin N) (l : Λ)
    {Tc : ℝ}
    (h_target : ∀ t ∈ Ioc 0 (C.horizon : ℝ), (C.reference z).target i t = Tc)
    (h_activity_zero : C.refAct z i 0 = 0)
    (h_trace_zero : mindTrace (C.refState z 0) i l = 0)
    (h_equal_rates : C.data.toPhysicalNoiseData.data.rate l =
      C.data.toPhysicalNoiseData.data.activity.ν)
    (h_presence : ∀ r, C.data.toPhysicalNoiseData.data.presence r = r l)
    (h_derivative : ∀ r k, C.data.toPhysicalNoiseData.data.presenceDerivative r k =
      if k=l then 1 else 0) :
    ∀ t ∈ Icc 0 (C.horizon : ℝ),
      C.refPresence z i t = presence Tc C.data.toPhysicalNoiseData.data.activity.ν t ∧
      assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z t) i =
        velocity Tc C.data.toPhysicalNoiseData.data.activity.ν t := by
  classical
  let nu := C.data.toPhysicalNoiseData.data.activity.ν
  have hnu : nu ≠ 0 := C.data.toPhysicalNoiseData.data.activity.ν_pos.ne'
  have hx (t) (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
      C.refAct z i t = Tc*(1-Real.exp (-nu*t)) := by
    have h := learningReference_activity_const (C.reference z) i le_rfl ht.1 ht.2
      (fun s hs ↦ h_target s ⟨hs.1,hs.2.trans ht.2⟩)
    change C.refAct z i t = referenceActivity _ _ (C.refAct z i 0) (t-0) at h
    rw [h_activity_zero] at h
    rw [h]
    unfold referenceActivity
    simp only [sub_zero,zero_sub]
    ring
  intro t ht
  have hr := (C.reference z).trace_convolution i l ht.1 ht.2
  change mindTrace (C.refState z t) i l =
    Real.exp (-C.data.toPhysicalNoiseData.data.rate l*t)*mindTrace (C.refState z 0) i l+
    C.data.toPhysicalNoiseData.data.rate l * ∫ s in (0:ℝ)..t,
      Real.exp (-C.data.toPhysicalNoiseData.data.rate l*(t-s))*C.refAct z i s at hr
  rw [h_trace_zero,h_equal_rates,mul_zero,zero_add] at hr
  have hint : (∫ s in (0:ℝ)..t, Real.exp (-nu*(t-s))*C.refAct z i s) =
      Tc*((1-Real.exp (-nu*t))/nu-t*Real.exp (-nu*t)) := by
    have he (s) : Real.exp (-nu*(t-s))*Real.exp (-nu*s) = Real.exp (-nu*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [intervalIntegral.integral_congr (g := fun s ↦
      Tc*(Real.exp (-nu*(t-s))-Real.exp (-nu*t))) (fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        rw [hx s ⟨hs.1,hs.2.trans ht.2⟩]
        calc
          _ = Tc*(Real.exp (-nu*(t-s))-Real.exp (-nu*(t-s))*Real.exp (-nu*s)) := by ring
          _ = _ := by rw [he]), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun s ↦ Real.exp (-nu*(t-s)))).intervalIntegrable _ _)
        intervalIntegrable_const,
      integral_exp_decay hnu]
    simp
  change mindTrace (C.refState z t) i l = nu * _ at hr
  rw [hint] at hr
  have htrace : mindTrace (C.refState z t) i l = presence Tc nu t := by
    rw [hr]
    unfold presence
    field_simp
    ring
  refine ⟨?_,?_⟩
  · change C.data.toPhysicalNoiseData.data.presence _ = _
    rw [h_presence,htrace]
  · simp only [assembledPresenceRate,h_derivative,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,h_equal_rates]
    change nu*(C.refAct z i t-mindTrace (C.refState z t) i l) = _
    rw [hx t ht,htrace]
    unfold presence velocity
    ring

/-- III continues learning throughout the derived onset profile. -/
theorem value (C : LearningRun Ω N n T Λ J noise) (z : Ω) (i : Fin N) (l : Λ)
    (a : T) (b : Fin n) {Tc : ℝ}
    (h_target : ∀ t ∈ Ioc 0 (C.horizon : ℝ), (C.reference z).target i t = Tc)
    (h_activity_zero : C.refAct z i 0 = 0)
    (h_trace_zero : mindTrace (C.refState z 0) i l = 0)
    (h_equal_rates : C.data.toPhysicalNoiseData.data.rate l =
      C.data.toPhysicalNoiseData.data.activity.ν)
    (h_presence : ∀ r, C.data.toPhysicalNoiseData.data.presence r = r l)
    (h_derivative : ∀ r k, C.data.toPhysicalNoiseData.data.presenceDerivative r k =
      if k=l then 1 else 0)
    (h_identity : ∀ v, C.data.toPhysicalNoiseData.data.response v = v)
    (h_delivery : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      C.data.toPhysicalNoiseData.data.reward ((C.reference z).input s) b = 0)
    (h_companions : ∀ s ∈ Icc 0 (C.horizon : ℝ), ∀ j, j ≠ i →
      (assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z s) j-
        C.refPresence z j s/C.data.toPhysicalNoiseData.data.τ a)*C.refValue z j b a s = 0) :
    let nu := C.data.toPhysicalNoiseData.data.activity.ν
    let eta := C.data.toPhysicalNoiseData.data.η b
    let tau := C.data.toPhysicalNoiseData.data.τ a
    ∀ t ∈ Icc 0 (C.horizon : ℝ),
      C.refValue z i b a t = C.refValue z i b a 0 *
        Real.exp (eta*(presence Tc nu t)^2/2-eta*squareIntegral Tc nu t/tau) ∧
      C.refSurprise z a b t = C.refValue z i b a t *
        (velocity Tc nu t-presence Tc nu t/tau) := by
  intro nu eta tau
  have hp := onset C z i l h_target h_activity_zero h_trace_zero h_equal_rates
    h_presence h_derivative
  have hs (s) (h : s ∈ Icc 0 (C.horizon : ℝ)) :
      C.refSurprise z a b s = C.refValue z i b a s *
        (velocity Tc nu s-presence Tc nu s/tau) := by
    unfold LearningRun.refSurprise assembledResidual
    rw [h_delivery s h,zero_add]
    change (∑ j, (assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z s) j-
      C.refPresence z j s/tau)*C.refValue z j b a s) = _
    rw [Finset.sum_eq_single i (fun j _ hji ↦ h_companions s h j hji)
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))), (hp s h).1,(hp s h).2]
    ring
  intro t ht
  refine ⟨?_,hs t ht⟩
  let mu := fun s ↦ -(eta*presence Tc nu s*(velocity Tc nu s-presence Tc nu s/tau))
  have hmu : Continuous mu := by unfold mu presence velocity; fun_prop
  have hv : Continuous (C.refValue z i b a) :=
    (continuous_apply _).comp ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous
  have heq : ∀ s ∈ Icc 0 t, C.refValue z i b a s = C.refValue z i b a 0+
      (∫ u in (0:ℝ)..s, (0-mu u*C.refValue z i b a u))+(fun _ ↦ (0:ℝ)) s := by
    intro s hsI
    have hch := learningRun_value_change C z i b a le_rfl hsI.1 (hsI.2.trans ht.2)
    have hi : (∫ u in (0:ℝ)..s, (0-mu u*C.refValue z i b a u)) =
        ∫ u in (0:ℝ)..s, C.refDrift z u (.inr (.inr (.inl (i,b,a)))) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hsI.1] at hu
      have huH : u ∈ Icc 0 (C.horizon : ℝ) := ⟨hu.1,hu.2.trans (hsI.2.trans ht.2)⟩
      dsimp only
      rw [learningRun_value_drift C h_identity,hs u huH,(hp u huH).1]
      dsimp only [mu,eta]
      ring
    rw [hi]
    linarith
  have hl := linear_variation ht.1 (C.refValue z i b a) (fun _ ↦ 0) mu (fun _ ↦ 0)
    (hmu.intervalIntegrable _ _) intervalIntegrable_const hv continuous_const heq
  simp only [mul_zero,sub_zero,intervalIntegral.integral_zero,add_zero] at hl
  have hexp : -(∫ u in (0:ℝ)..t, mu u) =
      eta*(presence Tc nu t)^2/2-eta*squareIntegral Tc nu t/tau := by
    rw [show (∫ u in (0:ℝ)..t, mu u) =
      -(∫ u in (0:ℝ)..t, eta*presence Tc nu u*(velocity Tc nu u-presence Tc nu u/tau))
        from intervalIntegral.integral_neg]
    rw [neg_neg,exponent_integral Tc eta tau
      C.data.toPhysicalNoiseData.data.activity.ν_pos.ne']
  rw [hl,hexp,mul_comm]

end OnsetCredit
end
end MindFormal

import MindFormal.Chapters.Ch04.ActualEnvelopes
import MindFormal.Chapters.Ch04.NativeTermination
import MindFormal.Chapters.Ch04.MovingExamination
import MindFormal.Run.NativeWriterKernel
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology

/-- EW10 with the complete signed forcing, obtained from the existing
scalar variation formula and the existing presence-innovation identity.
The damping kernel uses the realized presence path; it is never claimed
to be an adapted stochastic-integral integrand. -/
theorem forced_value_kernel {eta tau t : ℝ} (ht : 0 ≤ t)
    (p pd v xi F : ℝ → ℝ) (hp : Continuous p) (hpd : Continuous pd)
    (hderiv : ∀ s, 0 < s → HasDerivAt p (pd s) s) (hv : Continuous v) (hxi : Continuous xi)
    (hF : IntervalIntegrable F volume 0 t)
    (heq : ∀ s ∈ Icc 0 t, v s = v 0+
      (∫ z in (0 : ℝ)..s, F z+eta*p z*(pd z-p z/tau)*v z)+xi s) :
    let loss := fun s ↦ eta/tau*p s^2
    let weight := fun s ↦ Real.exp (-(eta*p s^2/2))
    let noise := valueInnovation eta p pd xi
    weight t*v t = doseRetention loss t*(weight 0*v 0)+
      (∫ s in (0 : ℝ)..t,doseKernel loss t s*(weight s*F s))+
      (noise t-∫ s in (0 : ℝ)..t,doseKernel loss t s*loss s*noise s) := by
  dsimp only
  let mu := fun s ↦ -(eta*p s*(pd s-p s/tau))
  let loss := fun s ↦ eta/tau*p s^2
  let w := fun s ↦ Real.exp (-(eta*p s^2/2))
  let c := w t*Real.exp (-∫ z in (0 : ℝ)..t,mu z)
  have hmu : Continuous mu := by dsimp [mu]; fun_prop
  have h_loss (s : ℝ) : (∫ z in (0 : ℝ)..s,loss z) = eta/tau*(∫ z in (0 : ℝ)..s,p z^2) :=
    intervalIntegral.integral_const_mul _ _
  have h_exp (s : ℝ) (hs : 0 ≤ s) : (∫ z in (0 : ℝ)..s,mu z) =
      -(eta*(p s^2-p 0^2)/2)+eta/tau*(∫ z in (0 : ℝ)..s,p z^2) :=
    presence_exponent p pd hp hpd hderiv hs
  have hi := value_innovation_identity (η := eta) (τ := tau) p pd xi hp hpd hderiv hxi ht
  have he := linear_variation ht v xi mu F (hmu.intervalIntegrable _ _) hF hv hxi
    (fun s hs ↦ by
      rw [heq s hs]
      congr 2
      apply intervalIntegral.integral_congr
      intro z _
      dsimp only [mu]
      ring)
  rw [hi] at he
  have hc : c = doseRetention loss t*w 0 := by
    dsimp only [c,w,doseRetention]
    rw [h_exp t ht,h_loss]
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hk (s : ℝ) (hs : 0 ≤ s) : c*Real.exp (∫ z in (0 : ℝ)..s,mu z) =
      doseKernel loss t s*w s := by
    dsimp only [c,w,doseKernel]
    rw [h_exp t ht,h_exp s hs,h_loss,h_loss]
    simp only [← Real.exp_add]
    congr 1
    ring
  have hc1 : c*Real.exp (eta*p 0^2/2)*Real.exp (eta/tau*(∫ z in (0 : ℝ)..t,p z^2)) = 1 := by
    dsimp only [c,w]
    rw [h_exp t ht]
    simp only [← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  have hkn (s : ℝ) : c*Real.exp (eta*p 0^2/2)*
      (eta/tau*p s^2*Real.exp (eta/tau*(∫ z in (0 : ℝ)..s,p z^2))) =
        doseKernel loss t s*loss s := by
    dsimp only [c,w,doseKernel,loss]
    rw [h_exp t ht,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    calc
      _ = (Real.exp (-(eta*p t^2/2))*Real.exp
        (-(-(eta*(p t^2-p 0^2)/2)+eta/tau*(∫ z in (0 : ℝ)..t,p z^2)))*
        Real.exp (eta*p 0^2/2)*Real.exp (eta/tau*(∫ z in (0 : ℝ)..s,p z^2)))*
          (eta/tau*p s^2) := by ring
      _ = _ := by
        simp only [← Real.exp_add]
        congr 2
        ring
  have hf : c*(∫ s in (0 : ℝ)..t,Real.exp (∫ z in (0 : ℝ)..s,mu z)*F s) =
      ∫ s in (0 : ℝ)..t,doseKernel loss t s*(w s*F s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [← mul_assoc,hk s hs.1]
    ring
  have hn : c*Real.exp (eta*p 0^2/2)*
      (∫ s in (0 : ℝ)..t,eta/tau*p s^2*Real.exp (eta/tau*(∫ z in (0 : ℝ)..s,p z^2))*
        valueInnovation eta p pd xi s) =
      ∫ s in (0 : ℝ)..t,doseKernel loss t s*loss s*valueInnovation eta p pd xi s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [← mul_assoc,hkn]
  have hall : w t*v t = c*v 0+
      c*(∫ s in (0 : ℝ)..t,Real.exp (∫ z in (0 : ℝ)..s,mu z)*F s)+
      c*Real.exp (eta*p 0^2/2)*Real.exp (eta/tau*(∫ z in (0 : ℝ)..t,p z^2))*
        valueInnovation eta p pd xi t-
      c*Real.exp (eta*p 0^2/2)*(∫ s in (0 : ℝ)..t,
        eta/tau*p s^2*Real.exp (eta/tau*(∫ z in (0 : ℝ)..s,p z^2))*valueInnovation eta p pd xi s) := by
    rw [he]
    dsimp only [c]
    ring
  rw [hf,hn,hc1,one_mul,hc] at hall
  change w t*v t = _
  rw [hall]
  ring

/-- EW13's fully evaluated bank on one element and horizon; all contents
are present in its forecast. Its presence, activity and delivery are held
only in this named reference calculation. -/
def deliveredReferenceBank {N : ℕ} (C v0 : Fin N → ℝ) (eta tau delivery t : ℝ) (i : Fin N) : ℝ :=
  v0 i+tau*C i/(∑ j, C j^2)*(delivery-(∑ j,C j*v0 j)/tau)*
    (1-Real.exp (-(eta*(∑ j,C j^2)/tau)*t))

/-- 04.34, EW13; L39. P: C,v0,eta,tau,delivery are the complete held
presence, entering bank, element rate, horizon and delivered element in the
named reference. E: hC and htau ensure its nonzero presence and horizon.
The initial bank, exact residual, every value derivative and retention of
every perpendicular bank projection are proved. Apply independently to
every element and horizon at its own native rates; no common-rate or
single-content restriction is made. -/
theorem movingExamination_delivered_reference {N : ℕ}
    (C v0 : Fin N → ℝ) (eta tau delivery : ℝ)
    (hC : 0 < ∑ j,C j^2) (htau : 0 < tau) :
    (∀ i, deliveredReferenceBank C v0 eta tau delivery 0 i = v0 i) ∧
    (∀ t, delivery-(∑ j,C j*deliveredReferenceBank C v0 eta tau delivery t j)/tau =
      (delivery-(∑ j,C j*v0 j)/tau)*Real.exp (-(eta*(∑ j,C j^2)/tau)*t)) ∧
    (∀ i t, HasDerivAt (fun t ↦ deliveredReferenceBank C v0 eta tau delivery t i)
      (eta*C i*(delivery-(∑ j,C j*deliveredReferenceBank C v0 eta tau delivery t j)/tau)) t) ∧
    (∀ a : Fin N → ℝ, (∑ j,a j*C j) = 0 → ∀ t,
      (∑ j,a j*(deliveredReferenceBank C v0 eta tau delivery t j-v0 j)) = 0) := by
  have hS : (∑ j,C j^2) ≠ 0 := hC.ne'
  have hr (t : ℝ) : delivery-(∑ j,C j*deliveredReferenceBank C v0 eta tau delivery t j)/tau =
      (delivery-(∑ j,C j*v0 j)/tau)*Real.exp (-(eta*(∑ j,C j^2)/tau)*t) := by
    have he : (∑ j,C j*deliveredReferenceBank C v0 eta tau delivery t j) =
        (∑ j,C j*v0 j)+tau*(delivery-(∑ j,C j*v0 j)/tau)*
          (1-Real.exp (-(eta*(∑ j,C j^2)/tau)*t)) := by
      dsimp only [deliveredReferenceBank]
      simp_rw [mul_add,Finset.sum_add_distrib]
      congr 1
      calc
        _ = (∑ j,C j^2)*(tau/(∑ j,C j^2)*(delivery-(∑ j,C j*v0 j)/tau)*
            (1-Real.exp (-(eta*(∑ j,C j^2)/tau)*t))) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by field_simp
    rw [he]
    field_simp
    ring
  refine ⟨fun i ↦ by simp [deliveredReferenceBank],hr,?_,?_⟩
  · intro i t
    rw [hr]
    have hd := (((((hasDerivAt_id t).const_mul (-(eta*(∑ j,C j^2)/tau))).exp).const_sub 1).const_mul
      (tau*C i/(∑ j,C j^2)*(delivery-(∑ j,C j*v0 j)/tau))).const_add (v0 i)
    simp only [id_eq,mul_one] at hd
    unfold deliveredReferenceBank
    convert hd using 1
    field_simp [hS,htau.ne']
  · intro a ha t
    dsimp only [deliveredReferenceBank]
    simp_rw [add_sub_cancel_left]
    calc
      _ = (∑ j,a j*C j)*(tau/(∑ j,C j^2)*(delivery-(∑ j,C j*v0 j)/tau)*
          (1-Real.exp (-(eta*(∑ j,C j^2)/tau)*t))) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [ha,zero_mul]

/-- 04.34, EW13; L39. P: Y0,Yinf,bar and rate are any one-rate affine
attention reference and threshold. E: h_rate,h_above,h_limit are the named
positive rate, decreasing starting qualification and supported limiting
qualification. Every finite time remains above the limiting score and
qualifies. This is EW13's delivered reference family, with awareness and
native priority still requiring their independent margins. -/
theorem movingExamination_reference_retains_qualification
    (Y0 Yinf bar rate : ℝ) (h_rate : 0 < rate)
    (h_above : Yinf < Y0) (h_limit : bar ≤ Yinf) :
    (∀ t : ℝ, 0 ≤ t → bar < Yinf+(Y0-Yinf)*Real.exp (-rate*t)) ∧
    Tendsto (fun t : ℝ ↦ Yinf+(Y0-Yinf)*Real.exp (-rate*t)) Filter.atTop (𝓝 Yinf) := by
  refine ⟨fun t _ ↦ h_limit.trans_lt (by nlinarith [Real.exp_pos (-rate*t)]),?_⟩
  have ht : Tendsto (fun t : ℝ ↦ -rate*t) Filter.atTop Filter.atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos h_rate)).mpr tendsto_id
  have he := Real.tendsto_exp_atBot.comp ht
  simpa using tendsto_const_nhds.add (he.const_mul (Y0-Yinf))


/-- The complete forcing of EW10, on the existing physical path. -/
def nativeValueForcing {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin n) (a : T) (s : ℝ) : ℝ :=
  G.data.η b*G.p s i*(G.data.reward (G.input s) b+
    ∑ j ∈ Finset.univ.erase i,
      (assembledPresenceRate G.data (G.state s) j-G.p s j/G.data.τ a)*G.v s j b a)

/-- Its integrability follows from the full native value equation and
the continuous diagonal term; no world-input continuity is imposed. -/
theorem nativeValueForcing_integrable {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin n) (a : T)
    (h_identity : ∀ δ, G.data.response δ = δ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (nativeValueForcing G i b a) volume 0 t := by
  have hp := actual_presence_continuous G i
  have hpd := actual_presence_rate_continuous G i
  have hv : Continuous (fun s ↦ G.v s i b a) := by
    unfold PhysicalGlobalData.v mindValue
    fun_prop
  have hc : Continuous (fun s ↦ G.data.η b*(G.p s i*
      assembledPresenceRate G.data (G.state s) i-G.p s i^2/G.data.τ a)*G.v s i b a) := by
    change Continuous (fun s ↦ G.data.η b*(actualPresence G i s*
      assembledPresenceRate G.data (G.state s) i-actualPresence G i s^2/G.data.τ a)*G.v s i b a)
    fun_prop
  have hi := (physicalGlobal_drift_coordinate_integrable G
    (.inr (.inr (.inl (i,b,a)))) le_rfl ht).sub (hc.intervalIntegrable _ _)
  apply hi.congr
  intro s _
  dsimp only [Pi.sub_apply]
  rw [movingExamination_complete_value_forcing G.data (G.input s) (G.pulse s)
    (G.state s) i b a h_identity]
  dsimp only [nativeValueForcing,PhysicalGlobalData.p,PhysicalGlobalData.v,
    PhysicalGlobalData.r]
  ring

/-- 04.34, EW10 on every admitted own-noise experiment. P: E,omega,i,b,a,t
choose its full path and one value coordinate. E: h_identity,ht are exactly
the named response and time domain. The transformed equation is derived
from III and native D4, with changing presence, delivery, every other bank,
native modes, world returns and own value innovation all retained. -/
theorem movingExamination_native_value_kernel
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : Fin n) (a : T)
    (h_identity : ∀ δ, E.mind.drift.response δ = δ) {t : ℝ} (ht : 0 ≤ t) :
    let G := E.supportHistory ω
    let p := fun s ↦ G.p s i
    let pd := fun s ↦ assembledPresenceRate G.data (G.state s) i
    let loss := fun s ↦ G.data.η b/G.data.τ a*p s^2
    let weight := fun s ↦ Real.exp (-(G.data.η b*p s^2/2))
    let noise := valueInnovation (G.data.η b) p pd
      (fun s ↦ G.driver s.toNNReal (.inr (.inr (.inl (i,b,a)))))
    weight t*G.v t i b a = doseRetention loss t*(weight 0*G.v 0 i b a)+
      (∫ s in (0 : ℝ)..t,doseKernel loss t s*(weight s*nativeValueForcing G i b a s))+
      (noise t-∫ s in (0 : ℝ)..t,doseKernel loss t s*loss s*noise s) := by
  dsimp only
  let G := E.supportHistory ω
  apply forced_value_kernel ht (fun s ↦ G.p s i)
    (fun s ↦ assembledPresenceRate G.data (G.state s) i) (fun s ↦ G.v s i b a)
    (fun s ↦ G.driver s.toNNReal (.inr (.inr (.inl (i,b,a)))))
    (nativeValueForcing G i b a) (actual_presence_continuous G i)
    (actual_presence_rate_continuous G i) ?_ (by unfold PhysicalGlobalData.v mindValue; fun_prop)
    (by fun_prop) (nativeValueForcing_integrable G i b a h_identity ht) ?_
  · intro s hs
    exact (physicalGlobal_presence_derivative G
      (canonicalPresence_hasFDeriv E.mind.drift E.admission.presence_differentiable)
      s hs.le i).hasDerivAt (Ici_mem_nhds hs)
  · intro s hs
    have he := movingExamination_value_forcing_on_own_run E ω i b a h_identity hs.1
    change G.v s i b a = _ at he
    rw [he]
    congr 2
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only [nativeValueForcing]
    ring

/-- EW11's scalar bound from the already proved EW10 identity. This is a
calculation helper; its identity is discharged by the native adapter. -/
theorem forced_value_bound_from_kernel {eta tau t H pp B noise : ℝ}
    (h_eta : 0 < eta) (h_tau : 0 < tau) (ht : 0 ≤ t) (htH : t ≤ H)
    (p pd v xi F : ℝ → ℝ) (hp : Continuous p) (hpd : Continuous pd)
    (hxi : Continuous xi) (hF : IntervalIntegrable F volume 0 t)
    (h_presence : ∀ s ∈ Icc 0 t, 0 ≤ p s ∧ p s ≤ pp)
    (hB : 0 ≤ B) (h_forcing : ∀ s ∈ Icc 0 t, |F s| ≤ B)
    (h_noise : ∀ s ∈ Icc 0 t, |valueInnovation eta p pd xi s| ≤ noise)
    (h_kernel :
      Real.exp (-(eta*p t^2/2))*v t =
        doseRetention (fun s ↦ eta/tau*p s^2) t*(Real.exp (-(eta*p 0^2/2))*v 0)+
        (∫ s in (0 : ℝ)..t,doseKernel (fun s ↦ eta/tau*p s^2) t s*
          (Real.exp (-(eta*p s^2/2))*F s))+
        (valueInnovation eta p pd xi t-∫ s in (0 : ℝ)..t,
          doseKernel (fun s ↦ eta/tau*p s^2) t s*(eta/tau*p s^2)*valueInnovation eta p pd xi s)) :
    |v t| ≤ Real.exp (eta*(pp^2-p 0^2)/2)*|v 0| *
      Real.exp (-(eta/tau)*(∫ s in (0 : ℝ)..t,p s^2))+
        Real.exp (eta*pp^2/2)*(B*H+2*noise) := by
  let loss := fun s ↦ eta/tau*p s^2
  let weight := fun s ↦ Real.exp (-(eta*p s^2/2))
  let Fw := fun s ↦ weight s*F s
  let Nn := valueInnovation eta p pd xi
  have hl : Continuous loss := by dsimp [loss]; fun_prop
  have hl0 (s : ℝ) : 0 ≤ loss s := by dsimp [loss]; positivity
  have hw : Continuous weight := by dsimp [weight]; fun_prop
  have hw1 (s : ℝ) : weight s ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p s)])
  have hni : Continuous (fun s ↦ eta*p s*pd s*weight s*xi s) := by fun_prop
  have hn : Continuous Nn :=
    (hw.mul hxi).add (intervalIntegral.continuous_primitive (fun a b ↦ hni.intervalIntegrable a b) 0)
  have hFi : IntervalIntegrable Fw volume 0 t := hF.continuousOn_mul hw.continuousOn
  have hkernel (s : ℝ) (hs : s ∈ Icc 0 t) : doseKernel loss t s ≤ 1 := by
    rw [doseKernel,Real.exp_le_one_iff]
    have hi := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall fun z ↦ hl0 z) (hl.intervalIntegrable (μ := volume) 0 t)
    linarith
  have hfb : forcingBill loss Fw t ≤ B*H := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..t,B := by
        apply intervalIntegral.integral_mono_on ht
          (hFi.norm.continuousOn_mul (doseKernel_continuousOn (hl.intervalIntegrable _ _)))
          intervalIntegrable_const
        intro s hs
        have hf : ‖Fw s‖ ≤ B := by
          rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_left (abs_nonneg (F s)) (hw1 s)).trans (h_forcing s hs)
        exact (mul_le_mul_of_nonneg_left hf (doseKernel_pos _ _ _).le).trans
          (mul_le_of_le_one_left hB (hkernel s hs))
      _ = B*t := by simp [mul_comm]
      _ ≤ B*H := mul_le_mul_of_nonneg_left htH hB
  have hz := damped_vector_bound ht (hl.intervalIntegrable _ _) (fun s _ ↦ hl0 s)
    hn.continuousOn (by simpa only [Real.norm_eq_abs] using h_noise)
    (by simpa only [smul_eq_mul] using h_kernel)
  have hz' : |weight t*v t| ≤ doseRetention loss t*(weight 0*|v 0|)+B*H+2*noise := by
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] at hz
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    change weight t*|v t| ≤ doseRetention loss t*(weight 0*|v 0|)+forcingBill loss Fw t+2*noise at hz
    linarith only [hz,hfb]
  have hp2 : p t^2 ≤ pp^2 := by
    obtain ⟨ha,hb⟩ := h_presence t ⟨ht,le_rfl⟩
    nlinarith
  have he : Real.exp (eta*p t^2/2) ≤ Real.exp (eta*pp^2/2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hscale : |v t| = Real.exp (eta*p t^2/2)*|weight t*v t| := by
    change |v t| = Real.exp (eta*p t^2/2)*|Real.exp (-(eta*p t^2/2))*v t|
    rw [abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add]
    simp
  have hcoeff : Real.exp (eta*pp^2/2)*weight 0 = Real.exp (eta*(pp^2-p 0^2)/2) := by
    change Real.exp (eta*pp^2/2)*Real.exp (-(eta*p 0^2/2)) = _
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (eta*pp^2/2)*|weight t*v t| := by
      rw [hscale]
      exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ ≤ Real.exp (eta*pp^2/2)*(doseRetention loss t*(weight 0*|v 0|)+B*H+2*noise) :=
      mul_le_mul_of_nonneg_left hz' (Real.exp_pos _).le
    _ = _ := by
      have hloss : doseRetention loss t = Real.exp (-(eta/tau)*(∫ s in (0 : ℝ)..t,p s^2)) := by
        rw [doseRetention,intervalIntegral.integral_const_mul]
        congr 1
        ring
      rw [hloss]
      calc
        _ = (Real.exp (eta*pp^2/2)*weight 0)*|v 0| *
            Real.exp (-(eta/tau)*(∫ s in (0 : ℝ)..t,p s^2))+
            Real.exp (eta*pp^2/2)*(B*H+2*noise) := by ring
        _ = _ := by rw [hcoeff]


/-- EW11 on the full own-noise run, with primary delivery and every other
present value retained separately in the forcing budget. -/
theorem movingExamination_native_value_bound
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : Fin n) (a : T)
    (h_identity : ∀ δ, E.mind.drift.response δ = δ)
    {t H pp delivery other noise : ℝ} (ht : 0 ≤ t) (htH : t ≤ H)
    (h_presence : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p s i ≤ pp)
    (h_delivery : ∀ s ∈ Icc 0 t, |(E.supportHistory ω).data.reward
      ((E.supportHistory ω).input s) b| ≤ delivery)
    (h_other : ∀ s ∈ Icc 0 t, |∑ j ∈ Finset.univ.erase i,
      (assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) j-
        (E.supportHistory ω).p s j/(E.supportHistory ω).data.τ a)*
          (E.supportHistory ω).v s j b a| ≤ other)
    (h_noise : ∀ s ∈ Icc 0 t, |valueInnovation (E.mind.drift.η b)
      (fun z ↦ (E.supportHistory ω).p z i)
      (fun z ↦ assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state z) i)
      (fun z ↦ (E.supportHistory ω).driver z.toNNReal (.inr (.inr (.inl (i,b,a))))) s| ≤ noise) :
    |(E.supportHistory ω).v t i b a| ≤
      Real.exp (E.mind.drift.η b*(pp^2-(E.supportHistory ω).p 0 i^2)/2)*
        |(E.supportHistory ω).v 0 i b a| *
          Real.exp (-(E.mind.drift.η b/E.mind.drift.τ a)*
            (∫ s in (0 : ℝ)..t,(E.supportHistory ω).p s i^2))+
      Real.exp (E.mind.drift.η b*pp^2/2)*(E.mind.drift.η b*pp*(delivery+other)*H+2*noise) := by
  let G := E.supportHistory ω
  have hp0 (s : ℝ) : 0 ≤ G.p s i := E.admission.presence_nonnegative _ ((G.realPath s).property.2 i)
  have hpp : 0 ≤ pp := (hp0 0).trans (h_presence 0 ⟨le_rfl,ht⟩)
  have hd : 0 ≤ delivery := (abs_nonneg _).trans (h_delivery 0 ⟨le_rfl,ht⟩)
  have ho : 0 ≤ other := (abs_nonneg _).trans (h_other 0 ⟨le_rfl,ht⟩)
  have heta : 0 < G.data.η b := E.admission.learning_positive b
  apply forced_value_bound_from_kernel (E.admission.learning_positive b)
    (E.admission.horizon_positive a) ht htH
    (fun s ↦ G.p s i) (fun s ↦ assembledPresenceRate G.data (G.state s) i)
    (fun s ↦ G.v s i b a) (fun s ↦ G.driver s.toNNReal (.inr (.inr (.inl (i,b,a)))))
    (nativeValueForcing G i b a) (actual_presence_continuous G i)
    (actual_presence_rate_continuous G i) (by fun_prop)
    (nativeValueForcing_integrable G i b a h_identity ht)
    (fun s hs ↦ ⟨hp0 s,h_presence s hs⟩) (by exact mul_nonneg (mul_nonneg heta.le hpp) (add_nonneg hd ho)) ?_ h_noise
    (movingExamination_native_value_kernel E ω i b a h_identity ht)
  intro s hs
  unfold nativeValueForcing
  rw [abs_mul,abs_mul,abs_of_pos heta,abs_of_nonneg (hp0 s)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h_presence s hs)
    (E.admission.learning_positive b).le)
    ((abs_add_le _ _).trans (add_le_add (h_delivery s hs) (h_other s hs)))
    (abs_nonneg _) (by positivity)

/-- Every value in EW13 is its computed limiting bank plus its own
transient; signed attention coefficients therefore retain all rates. -/
theorem movingExamination_reference_score {N n : ℕ} {T : Type*} [Fintype T]
    (C : Fin N → ℝ) (v0 : Fin N → Fin n → T → ℝ)
    (eta : Fin n → ℝ) (tau : T → ℝ) (delivery : Fin n → ℝ)
    (chi : Fin n → T → ℝ) (activity : ℝ) (i : Fin N) (t : ℝ) :
    activity+∑ b,∑ a,chi b a*deliveredReferenceBank C (fun j ↦ v0 j b a)
      (eta b) (tau a) (delivery b) t i =
    (activity+∑ b,∑ a,chi b a*(v0 i b a+
      tau a*C i/(∑ j,C j^2)*(delivery b-(∑ j,C j*v0 j b a)/tau a)))+
    ∑ b,∑ a,chi b a*(v0 i b a-(v0 i b a+
      tau a*C i/(∑ j,C j^2)*(delivery b-(∑ j,C j*v0 j b a)/tau a)))*
        Real.exp (-(eta b*(∑ j,C j^2)/tau a)*t) := by
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [deliveredReferenceBank]
  ring

/-- EW13's one-rate score crosses exactly at its printed logarithm,
including equality qualification and strict exclusion afterwards. -/
theorem movingExamination_reference_crossing (Y0 Yinf bar rate : ℝ)
    (h_rate : 0 < rate) (h_start : bar < Y0) (h_limit : Yinf < bar) :
    let tstar := Real.log ((Y0-Yinf)/(bar-Yinf))/rate
    0 < tstar ∧
    (∀ t : ℝ, bar ≤ Yinf+(Y0-Yinf)*Real.exp (-rate*t) ↔ t ≤ tstar) ∧
    (Yinf+(Y0-Yinf)*Real.exp (-rate*tstar) = bar) := by
  dsimp only
  have ha : 0 < Y0-Yinf := by linarith
  have hb : 0 < bar-Yinf := sub_pos.mpr h_limit
  have hr : 1 < (Y0-Yinf)/(bar-Yinf) := (one_lt_div hb).mpr (by linarith)
  have hi (t : ℝ) : bar ≤ Yinf+(Y0-Yinf)*Real.exp (-rate*t) ↔
      t ≤ Real.log ((Y0-Yinf)/(bar-Yinf))/rate := by
    rw [le_div_iff₀ h_rate]
    have hl : Real.log ((bar-Yinf)/(Y0-Yinf)) = -Real.log ((Y0-Yinf)/(bar-Yinf)) := by
      rw [Real.log_div hb.ne' ha.ne',Real.log_div ha.ne' hb.ne']
      ring
    have he : bar ≤ Yinf+(Y0-Yinf)*Real.exp (-rate*t) ↔
        Real.log ((bar-Yinf)/(Y0-Yinf)) ≤ -rate*t := by
      rw [Real.log_le_iff_le_exp (div_pos hb ha),div_le_iff₀ ha]
      constructor <;> intro h <;> nlinarith
    rw [he,hl]
    constructor <;> intro h <;> nlinarith
  refine ⟨div_pos (Real.log_pos hr) h_rate,hi,?_⟩
  have h_exp : Real.exp (-rate*(Real.log ((Y0-Yinf)/(bar-Yinf))/rate)) =
      (bar-Yinf)/(Y0-Yinf) := by
    have hlog : -rate*(Real.log ((Y0-Yinf)/(bar-Yinf))/rate) =
        Real.log ((bar-Yinf)/(Y0-Yinf)) := by
      rw [Real.log_div hb.ne' ha.ne',Real.log_div ha.ne' hb.ne']
      field_simp
      ring
    rw [hlog,Real.exp_log (div_pos hb ha)]
  rw [h_exp]
  field_simp
  ring


/-- The vector score part of EW12, retaining all signed read coefficients,
all element rates and horizons, and every forcing remainder separately. -/
theorem affine_bank_discount_score {n : ℕ} {T : Type*} [Fintype T]
    (chi A R rate : Fin n → T → ℝ) {x xp bar eps exposure dstar : ℝ}
    (v : Fin n → T → ℝ) (hA : ∀ b a, 0 ≤ A b a)
    (h_rate : ∀ b a, chi b a ≠ 0 → dstar ≤ rate b a)
    (h_exposure : 0 ≤ exposure) (hx : x ≤ xp)
    (hv : ∀ b a, |v b a| ≤ A b a*Real.exp (-rate b a*exposure)+R b a)
    (h_margin : xp+(∑ b,∑ a,|chi b a| *A b a)*Real.exp (-dstar*exposure)+
      (∑ b,∑ a,|chi b a| *R b a) ≤ bar-eps) :
    x+∑ b,∑ a,chi b a*v b a ≤ bar-eps := by
  have hc (b : Fin n) (a : T) : chi b a*v b a ≤
      |chi b a| *A b a*Real.exp (-dstar*exposure)+|chi b a| *R b a := by
    by_cases h : chi b a = 0
    · simp [h]
    · have he : Real.exp (-rate b a*exposure) ≤ Real.exp (-dstar*exposure) :=
        Real.exp_le_exp.mpr (by nlinarith [h_rate b a h])
      calc
        _ ≤ |chi b a| *|v b a| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |chi b a| *(A b a*Real.exp (-rate b a*exposure)+R b a) :=
          mul_le_mul_of_nonneg_left (hv b a) (abs_nonneg _)
        _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left he
            (mul_nonneg (abs_nonneg (chi b a)) (hA b a))]
  have hs := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
    Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hc b a
  simp only [Finset.sum_add_distrib,← Finset.sum_mul] at hs
  linarith

/-- EW12's exact vector logarithm, before substituting D4's exposure clock. -/
theorem vector_discount_threshold {V D rate exposure : ℝ}
    (hD : 0 < D) (hV : D < V) (hr : 0 < rate)
    (hexposure : Real.log (V/D)/rate ≤ exposure) :
    V*Real.exp (-rate*exposure) ≤ D := by
  have hV0 : 0 < V := hD.trans hV
  have he : Real.exp (-rate*exposure) ≤ Real.exp (-Real.log (V/D)) :=
    Real.exp_le_exp.mpr (by have h := (div_le_iff₀ hr).mp hexposure; nlinarith)
  calc
    _ ≤ V*Real.exp (-Real.log (V/D)) := mul_le_mul_of_nonneg_left he hV0.le
    _ = D := by rw [Real.exp_neg,Real.exp_log (div_pos hV0 hD)]; field_simp

/-- EW10--12 on the constructed own-noise path. All budgets run through
H after any native mode or returned-input change. Its linear presence is a
named shape, not a held trace. The score bound, every later native IV
exclusion, and expiry of any earlier pulse are conclusions. -/
theorem movingExamination_native_ending
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (l : Λ)
    (chi : Fin n → T → ℝ) (delivery : Fin n → ℝ) (other noise : Fin n → T → ℝ)
    {H pp xp eps dstar : ℝ}
    (h_identity : ∀ δ, E.mind.drift.response δ = δ)
    (h_presence_shape : ∀ r, 0 ≤ r → E.mind.drift.presence r = r l)
    (h_score : ∀ z : NativeReadState n T,
      E.mind.reads.attention z = (z.val.1 : ℝ)+∑ b,∑ a,chi b a*z.val.2 b a)
    (h_eps : 0 < eps) (h_rate : 0 < dstar)
    (h_rates : ∀ b a, chi b a ≠ 0 → dstar ≤ E.mind.drift.η b/E.mind.drift.τ a)
    (h_presence : ∀ s ∈ Icc 0 H, (E.supportHistory ω).p s i ≤ pp)
    (h_activity : ∀ s ∈ Icc 0 H, (E.supportHistory ω).x s i ≤ xp)
    (h_delivery : ∀ b s, s ∈ Icc 0 H → |(E.supportHistory ω).data.reward
      ((E.supportHistory ω).input s) b| ≤ delivery b)
    (h_other : ∀ b a s, s ∈ Icc 0 H → |∑ j ∈ Finset.univ.erase i,
      (assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) j-
        (E.supportHistory ω).p s j/(E.supportHistory ω).data.τ a)*
          (E.supportHistory ω).v s j b a| ≤ other b a)
    (h_noise : ∀ b a s, s ∈ Icc 0 H → |valueInnovation (E.mind.drift.η b)
      (fun z ↦ (E.supportHistory ω).p z i)
      (fun z ↦ assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state z) i)
      (fun z ↦ (E.supportHistory ω).driver z.toNNReal (.inr (.inr (.inl (i,b,a))))) s| ≤ noise b a) :
    let G := E.supportHistory ω
    let A := fun b a ↦ Real.exp (G.data.η b*(pp^2-G.p 0 i^2)/2)*|G.v 0 i b a|
    let R := fun b a ↦ Real.exp (G.data.η b*pp^2/2)*
      (G.data.η b*pp*(delivery b+other b a)*H+2*noise b a)
    let V := ∑ b,∑ a,|chi b a| *A b a
    let D := G.reads.attentionBar-eps-xp-∑ b,∑ a,|chi b a| *R b a
    let Q := Real.log (V/D)/dstar
    let finish := exposureClock (G.data.rate l) (G.p 0 i) Q
    0 < G.p 0 i → 0 < D → D < V → Q < G.p 0 i^2/(2*G.data.rate l) →
      finish+G.pause true < H →
      (∀ t ∈ Icc finish H, G.reads.attention (physicalReadState i (G.realPath t)) ≤
        G.reads.attentionBar-eps) ∧
      (∀ k t, finish ≤ t → ((G.native H true).search k).event ≠ some (t,i)) ∧
      (∀ t ∈ Icc 0 H, finish+G.pause true ≤ t → G.pulse t i = 0) := by
  dsimp only
  let G := E.supportHistory ω
  let A := fun b a ↦ Real.exp (G.data.η b*(pp^2-G.p 0 i^2)/2)*|G.v 0 i b a|
  let R := fun b a ↦ Real.exp (G.data.η b*pp^2/2)*
    (G.data.η b*pp*(delivery b+other b a)*H+2*noise b a)
  let V := ∑ b,∑ a,|chi b a| *A b a
  let D := G.reads.attentionBar-eps-xp-∑ b,∑ a,|chi b a| *R b a
  let Q := Real.log (V/D)/dstar
  let finish := exposureClock (G.data.rate l) (G.p 0 i) Q
  intro hp0 hD hV hupper hfinish
  have hQ : 0 < Q := div_pos (Real.log_pos ((one_lt_div hD).mpr hV)) h_rate
  have hclock := exposureClock_properties (E.admission.rate_positive l) hp0 hQ hupper
  have hshape (t : ℝ) : G.p t i = mindTrace (G.state t) i l :=
    h_presence_shape _ ((G.realPath t).property.2 i)
  have hs (t : ℝ) (ht : t ∈ Icc finish H) :
      G.reads.attention (physicalReadState i (G.realPath t)) ≤ G.reads.attentionBar-eps := by
    have ht0 : 0 ≤ t := hclock.1.trans ht.1
    have hex : Q ≤ ∫ s in (0 : ℝ)..t,G.p s i^2 := by
      calc
        _ ≤ G.p 0 i^2/(2*G.data.rate l)*(1-Real.exp (-2*G.data.rate l*t)) :=
          exposureClock_lower (E.admission.rate_positive l) hp0 hQ hupper ht.1
        _ ≤ ∫ s in (0 : ℝ)..t,mindTrace (G.state s) i l^2 :=
          G.trace_exposure_lower i l (E.admission.rate_positive l) hp0.le (by rw [hshape 0]) ht0
        _ = _ := by simp_rw [hshape]
    have hex0 : 0 ≤ ∫ s in (0 : ℝ)..t,G.p s i^2 := hQ.le.trans hex
    rw [show G.reads.attention (physicalReadState i (G.realPath t)) =
      G.x t i+∑ b,∑ a,chi b a*G.v t i b a from h_score _]
    apply affine_bank_discount_score chi A R
      (fun b a ↦ G.data.η b/G.data.τ a) (fun b a ↦ G.v t i b a)
      (fun b a ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      h_rates hex0 (h_activity t ⟨ht0,ht.2⟩) ?_ ?_
    · intro b a
      exact movingExamination_native_value_bound E ω i b a h_identity ht0 ht.2
        (fun s hs ↦ h_presence s ⟨hs.1,hs.2.trans ht.2⟩)
        (fun s hs ↦ h_delivery b s ⟨hs.1,hs.2.trans ht.2⟩)
        (fun s hs ↦ h_other b a s ⟨hs.1,hs.2.trans ht.2⟩)
        (fun s hs ↦ h_noise b a s ⟨hs.1,hs.2.trans ht.2⟩)
    · have hb := vector_discount_threshold hD hV h_rate hex
      change V*Real.exp (-dstar*(∫ s in (0 : ℝ)..t,G.p s i^2)) ≤ D at hb
      change xp+V*Real.exp (-dstar*(∫ s in (0 : ℝ)..t,G.p s i^2))+
        (∑ b,∑ a,|chi b a| *R b a) ≤ G.reads.attentionBar-eps
      dsimp only [D] at hb
      linarith
  have hs' (t : ℝ) (ht : t ∈ Icc finish H) :
      G.reads.attention (physicalReadState i (G.realPath t)) < G.reads.attentionBar :=
    (hs t ht).trans_lt (sub_lt_self _ h_eps)
  exact ⟨hs,G.focus_excluded_from_score H finish i hs',G.pulse_expires_from_score H finish i hs'⟩

/-- Terminal bank in EW13; the perpendicular initial component is retained. -/
def deliveredReferenceLimit {N : ℕ} (C v0 : Fin N → ℝ) (tau delivery : ℝ) (i : Fin N) : ℝ :=
  v0 i+tau*C i/(∑ j,C j^2)*(delivery-(∑ j,C j*v0 j)/tau)

def deliveredReferenceScore {N n : ℕ} {T : Type*} [Fintype T]
    (C : Fin N → ℝ) (v0 : Fin N → Fin n → T → ℝ)
    (eta : Fin n → ℝ) (tau : T → ℝ) (delivery : Fin n → ℝ)
    (chi : Fin n → T → ℝ) (activity : ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  activity+∑ b,∑ a,chi b a*deliveredReferenceBank C (fun j ↦ v0 j b a)
    (eta b) (tau a) (delivery b) t i

/-- The ONE-contributing-rate specialization is derived from the full
finite bank sum; no equality of a native trajectory to a scalar curve is
assumed. Signed coefficients and zero unused coefficients are retained. -/
theorem movingExamination_reference_one_rate {N n : ℕ} {T : Type*} [Fintype T]
    (C : Fin N → ℝ) (v0 : Fin N → Fin n → T → ℝ)
    (eta : Fin n → ℝ) (tau : T → ℝ) (delivery : Fin n → ℝ)
    (chi : Fin n → T → ℝ) (activity : ℝ) (i : Fin N) (rate t : ℝ)
    (h_rate : ∀ b a, chi b a ≠ 0 → eta b*(∑ j,C j^2)/tau a = rate) :
    let Y0 := activity+∑ b,∑ a,chi b a*v0 i b a
    let Yinf := activity+∑ b,∑ a,chi b a*deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i
    deliveredReferenceScore C v0 eta tau delivery chi activity i t = Yinf+(Y0-Yinf)*Real.exp (-rate*t) := by
  dsimp only
  rw [deliveredReferenceScore,movingExamination_reference_score]
  have hs : (∑ b,∑ a,chi b a*(v0 i b a-deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i)*
      Real.exp (-(eta b*(∑ j,C j^2)/tau a)*t)) =
      (∑ b,∑ a,chi b a*(v0 i b a-deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i))*
        Real.exp (-rate*t) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hc : chi b a = 0
    · simp only [hc,zero_mul]
    · rw [h_rate b a hc]
  change (activity+∑ b,∑ a,chi b a*deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i)+
    (∑ b,∑ a,chi b a*(v0 i b a-deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i)*
      Real.exp (-(eta b*(∑ j,C j^2)/tau a)*t)) = _
  rw [hs]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

/-- EW13's native bank family has genuine cases that never lose threshold
qualification. P: its complete held reference data and affine score. E:
h_rates is only the named one-contributing-rate specialization; h_rate,
h_start and h_limit are the positive rate, decreasing start and retained
limiting qualification. The score is computed from the explicit bank.
Awareness and native priority still need their separate margins. -/
theorem movingExamination_delivered_persistence {N n : ℕ} {T : Type*} [Fintype T]
    (C : Fin N → ℝ) (v0 : Fin N → Fin n → T → ℝ)
    (eta : Fin n → ℝ) (tau : T → ℝ) (delivery : Fin n → ℝ)
    (chi : Fin n → T → ℝ) (activity : ℝ) (i : Fin N) (rate bar : ℝ)
    (h_rates : ∀ b a, chi b a ≠ 0 → eta b*(∑ j,C j^2)/tau a = rate)
    (h_rate : 0 < rate)
    (h_start : activity+(∑ b,∑ a,chi b a*deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i) <
      activity+(∑ b,∑ a,chi b a*v0 i b a))
    (h_limit : bar ≤ activity+∑ b,∑ a,chi b a*deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i) :
    (∀ t : ℝ, 0 ≤ t → bar < deliveredReferenceScore C v0 eta tau delivery chi activity i t) ∧
    Tendsto (deliveredReferenceScore C v0 eta tau delivery chi activity i) atTop
      (𝓝 (activity+∑ b,∑ a,chi b a*deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i)) := by
  have he := movingExamination_reference_retains_qualification _ _ bar rate h_rate h_start h_limit
  constructor
  · intro t ht
    rw [movingExamination_reference_one_rate C v0 eta tau delivery chi activity i rate t h_rates]
    exact he.1 t ht
  · have hf := funext (fun t ↦
      movingExamination_reference_one_rate C v0 eta tau delivery chi activity i rate t h_rates)
    rw [hf]
    exact he.2

/-- EW13 complete family: each element/horizon bank, its exact residual and
derivative, perpendicular retention, the full signed multi-rate score, and
the exact one-contributing-rate logarithm. P: the displayed held complete
presence, activity, entering banks and delivery, and the affine read.
E: hC,h_tau are the nonzero presence and positive horizons; the final
conditional branch names exactly its one-rate, positive rate and strict
crossing conditions. These holds belong only to the reference. -/
theorem movingExamination_complete_reference {N n : ℕ} {T : Type*} [Fintype T]
    (C : Fin N → ℝ) (v0 : Fin N → Fin n → T → ℝ)
    (eta : Fin n → ℝ) (tau : T → ℝ) (delivery : Fin n → ℝ)
    (chi : Fin n → T → ℝ) (activity : ℝ) (i : Fin N)
    (hC : 0 < ∑ j,C j^2) (h_tau : ∀ a, 0 < tau a) :
    (∀ b alpha, (∀ i, deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) 0 i = (fun j ↦ v0 j b alpha) i) ∧
    (∀ t, (delivery b)-(∑ j,C j*deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) t j)/(tau alpha) =
      ((delivery b)-(∑ j,C j*(fun j ↦ v0 j b alpha) j)/(tau alpha))*Real.exp (-((eta b)*(∑ j,C j^2)/(tau alpha))*t)) ∧
    (∀ i t, HasDerivAt (fun t ↦ deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) t i)
      ((eta b)*C i*((delivery b)-(∑ j,C j*deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) t j)/(tau alpha))) t) ∧
    (∀ a : Fin N → ℝ, (∑ j,a j*C j) = 0 → ∀ t,
      (∑ j,a j*(deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) t j-(fun j ↦ v0 j b alpha) j)) = 0)) ∧
    (∀ t, activity+∑ b,∑ a,chi b a*deliveredReferenceBank C (fun j ↦ v0 j b a)
      (eta b) (tau a) (delivery b) t i =
    (activity+∑ b,∑ a,chi b a*(v0 i b a+
      tau a*C i/(∑ j,C j^2)*(delivery b-(∑ j,C j*v0 j b a)/tau a)))+
    ∑ b,∑ a,chi b a*(v0 i b a-(v0 i b a+
      tau a*C i/(∑ j,C j^2)*(delivery b-(∑ j,C j*v0 j b a)/tau a)))*
        Real.exp (-(eta b*(∑ j,C j^2)/tau a)*t)) ∧
    (∀ rate : ℝ, (∀ b a, chi b a ≠ 0 → eta b*(∑ j,C j^2)/tau a = rate) → 0 < rate →
      let Y0 := activity+∑ b,∑ a,chi b a*v0 i b a
      let Yinf := activity+∑ b,∑ a,chi b a*deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i
      ∀ bar : ℝ, bar < Y0 → Yinf < bar →
      let tstar := Real.log ((Y0-Yinf)/(bar-Yinf))/rate
      0 < tstar ∧
      (∀ t : ℝ, bar ≤ deliveredReferenceScore C v0 eta tau delivery chi activity i t ↔ t ≤ tstar) ∧
      deliveredReferenceScore C v0 eta tau delivery chi activity i tstar = bar) := by
  refine ⟨fun b a ↦ movingExamination_delivered_reference C (fun j ↦ v0 j b a)
      (eta b) (tau a) (delivery b) hC (h_tau a),
    fun t ↦ movingExamination_reference_score C v0 eta tau delivery chi activity i t,?_⟩
  intro rate h_rates h_rate
  dsimp only
  intro bar h_start h_limit
  have h := movingExamination_reference_crossing _ _ bar rate h_rate h_start h_limit
  simpa only [movingExamination_reference_one_rate C v0 eta tau delivery chi activity i rate _ h_rates] using h

end
end MindFormal

import MindFormal.Chapters.Ch08.TwoTraceCredit
import MindFormal.Chapters.Ch08.TemplateErrors
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Finite C3 signs with the complete deterministic discrepancy and the
existing native corridor. The held trace calculation never clamps a run. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology BigOperators

/-- The full homogeneous two-trace writer is a time-dependent linear map. -/
def twoTraceWriter (a b lam eta tau : ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (eta*(inner ℝ (twoTraceVelocity a b lam t) v-
    inner ℝ (twoTracePresence a b lam t) v/tau)) • twoTracePresence a b lam t

/-- The complete reference mismatch, including other presences, delivery,
learning coefficients and preparation, is charged before native transfer.
The mismatch is an evaluation of the two full drifts, not a supplied error
bound between their solved paths. -/
theorem two_trace_reference_error {a b lam eta tau H εin : ℝ}
    (heta : 0 ≤ eta) (htau : 0<tau) (hH : 0 ≤ H)
    (v u f : ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 H)
    (hu : AbsolutelyContinuousOnInterval u 0 H)
    (veq : ∀ᵐ t,t ∈ Ioo 0 H → HasDerivAt v (f t) t)
    (ueq : ∀ᵐ t,t ∈ Ioo 0 H → HasDerivAt u (twoTraceWriter a b lam eta tau t (u t)) t)
    (entrance : ‖v 0-u 0‖ ≤ εin)
    (hΔ : IntervalIntegrable Δ volume 0 H) (hΔ0 : ∀ t ∈ Icc 0 H,0 ≤ Δ t)
    (mismatch : ∀ᵐ t,t ∈ Ioo 0 H → ‖f t-twoTraceWriter a b lam eta tau t (v t)‖ ≤ Δ t) :
    let d := fun t ↦ eta*‖twoTracePresence a b lam t‖*
      (‖twoTraceVelocity a b lam t‖+‖twoTracePresence a b lam t‖/tau)
    ∀ t ∈ Icc 0 H,‖v t-u t‖ ≤
      (εin+∫ s in (0:ℝ)..H,Δ s)*exp (∫ s in (0:ℝ)..H,d s) := by
  intro d
  let e := fun t ↦ v t-u t
  have hd0 t : 0 ≤ d t := by dsimp [d]; positivity
  have hd : IntervalIntegrable d volume 0 H := by
    apply Continuous.intervalIntegrable
    dsimp [d,twoTracePresence,twoTraceVelocity,twoTraceShape]
    fun_prop
  have heq t : twoTraceWriter a b lam eta tau t (v t)-
      twoTraceWriter a b lam eta tau t (u t)=twoTraceWriter a b lam eta tau t (e t) := by
    dsimp [twoTraceWriter,e]
    simp only [inner_sub_right]
    module
  have hed : ∀ᵐ t,t ∈ Ioo 0 H → DifferentiableAt ℝ e t := by
    filter_upwards [veq,ueq] with t hvd hud ht
    exact ((hvd ht).sub (hud ht)).differentiableAt
  have henergy : ∀ᵐ t,t ∈ Ioo 0 H →
      inner ℝ (e t) (deriv e t) ≤ d t*‖e t‖^2+Δ t*‖e t‖ := by
    filter_upwards [veq,ueq,mismatch] with t hvd hud hm ht
    have heder := (hvd ht).sub (hud ht)
    change HasDerivAt e _ t at heder
    rw [heder.deriv]
    have hb : ‖f t-twoTraceWriter a b lam eta tau t (u t)‖ ≤ d t*‖e t‖+Δ t := by
      calc
        _ = ‖(f t-twoTraceWriter a b lam eta tau t (v t))+
            (twoTraceWriter a b lam eta tau t (v t)-
              twoTraceWriter a b lam eta tau t (u t))‖ := by congr 1; abel
        _ ≤ ‖f t-twoTraceWriter a b lam eta tau t (v t)‖+
            ‖twoTraceWriter a b lam eta tau t (v t)-
              twoTraceWriter a b lam eta tau t (u t)‖ := norm_add_le _ _
        _ ≤ Δ t+d t*‖e t‖ := by
          apply add_le_add (hm ht)
          rw [heq]
          exact homogeneous_credit_speed _ _ _ heta htau
        _ = _ := by ring
    calc
      _ ≤ ‖e t‖*‖f t-twoTraceWriter a b lam eta tau t (u t)‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖e t‖*(d t*‖e t‖+Δ t) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by ring
  have hb := template_energy_gronwall hH (hv.fun_sub hu) hed hd hΔ
    (fun t _ ↦ hd0 t) hΔ0 henergy
  intro t ht
  have hi : (∫ s in (0:ℝ)..t,Δ s) ≤ ∫ s in (0:ℝ)..H,Δ s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hΔ0 s ⟨hs.1.le,hs.2⟩) hΔ
  have hdi : (∫ s in (0:ℝ)..t,d s) ≤ ∫ s in (0:ℝ)..H,d s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun s ↦ hd0 s) hd
  exact (hb t ht).trans (mul_le_mul (add_le_add entrance hi) (exp_le_exp.mpr hdi)
    (exp_pos _).le (add_nonneg ((norm_nonneg _).trans entrance)
      (intervalIntegral.integral_nonneg hH hΔ0)))


set_option maxHeartbeats 1000000 in
-- The certificate combines the vector comparison, improper limit and two numerical controls.
/-- Full C3 and its finite native certificate. P: an arbitrary native
experiment, a learned entering value and the held two-trace comparison.
E: the verified continuing reference, complete drift discrepancy and
corridor controls. Both numerical controls retain strictly positive noise;
all preparation and coefficient-motion errors enter the computed bill. -/
theorem native_two_trace_certificate {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (A : StateLearning Ω N n T Λ J) (hA : A.Contained) (hinput : A.control.εu=0)
    (content : Fin 2 → Fin N) (bval : Fin n) (q : T)
    {a b lam eta tau V εin : ℝ} (ha : 0<a) (hb : 0 ≤ b)
    (hlam : 0<lam) (heta : 0 ≤ eta) (htau : 0<tau) (hV : 0<V)
    (v u f : Ω → ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : Ω → ℝ → ℝ)
    (verified : ∀ z t j,v z t j=
      A.run.refCoordinate z (.inr (.inr (.inl (content j,bval,q)))) t)
    (hv : ∀ z ∈ A.run.good,AbsolutelyContinuousOnInterval (v z) 0 A.horizon)
    (hu : ∀ z ∈ A.run.good,AbsolutelyContinuousOnInterval (u z) 0 A.horizon)
    (veq : ∀ z ∈ A.run.good,∀ᵐ t,t ∈ Ioo 0 (A.horizon:ℝ) → HasDerivAt (v z) (f z t) t)
    (ueq : ∀ z,∀ t ∈ Ici (0:ℝ),HasDerivAt (u z)
      (twoTraceWriter a b lam eta tau t (u z t)) t)
    (u0 : ∀ z,u z 0=WithLp.toLp 2 ![0,V])
    (entrance : ∀ z ∈ A.run.good,‖v z 0-u z 0‖ ≤ εin)
    (hΔ : ∀ z ∈ A.run.good,IntervalIntegrable (Δ z) volume 0 (A.horizon:ℝ))
    (hΔ0 : ∀ z ∈ A.run.good,∀ t ∈ Icc 0 (A.horizon:ℝ),0 ≤ Δ z t)
    (mismatch : ∀ z ∈ A.run.good,∀ᵐ t,t ∈ Ioo 0 (A.horizon:ℝ) →
      ‖f z t-twoTraceWriter a b lam eta tau t (v z t)‖ ≤ Δ z t) :
    let H : ℝ := A.horizon
    let lead := eta*a*b*V*(2*lam*tau-3)/(4*lam*tau)
    let B := eta^2*V*exp (eta*(a^2+b^2))*(a^2+b^2)*a*sqrt (a^2+b^2)*
      (1/2+21/(8*(lam*tau))+3/(lam*tau)^2)
    let tail := eta*a*b*V*((1/2:ℝ)*(1+lam*H)^2*exp (-2*lam*H)+
      (lam*H+2)*exp (-lam*H)/(lam*tau))
    let motion := fun z ↦ A.run.control.error+(εin+∫ s in (0:ℝ)..H,Δ z s)*
      exp (∫ s in (0:ℝ)..H,eta*‖twoTracePresence a b lam s‖*
        (‖twoTraceVelocity a b lam s‖+‖twoTracePresence a b lam s‖/tau))
    let actual := fun z ↦ A.run.coordinate z (.inr (.inr (.inl (content 0,bval,q)))) H
    MeasurableSet A.run.good ∧ 1-A.run.control.failure ≤ A.run.data.μ.real A.run.good ∧
    (∀ᵐ z ∂A.run.data.μ,z ∈ A.run.good → A.experiment.OnOwnNoise z A.horizon) ∧
    ∀ z ∈ A.run.good,
      (∃ r : ℝ,Tendsto (fun t ↦ u z t 0) atTop (𝓝 (lead+r)) ∧ |r| ≤ B) ∧
      |actual z-lead| ≤ B+tail+motion z ∧
      (B+tail+motion z<lead → 0<actual z) ∧
      (lead< -(B+tail+motion z) → actual z<0) ∧
      (a=1/10 → b=1/10 → eta=1/1000 → lam*tau=2 → H=20/lam → motion z<V/10000000 →
        ∃ limit : ℝ,Tendsto (fun t ↦ u z t 0) atTop (𝓝 limit) ∧ 0<limit ∧ 0<actual z) ∧
      (a=1/10 → b=1/10 → eta=1/1000 → lam*tau=1 → H=20/lam → motion z<V/10000000 →
        ∃ limit : ℝ,Tendsto (fun t ↦ u z t 0) atTop (𝓝 limit) ∧ limit<0 ∧ actual z<0) := by
  intro H lead B tail motion actual
  have hs := A.own_tube hA hinput
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
  intro z hz
  have hcomp := two_trace_reference_error heta htau A.horizon.coe_nonneg
    (v z) (u z) (f z) (Δ z) (hv z hz) (hu z hz) (veq z hz)
    (by filter_upwards [] with t ht
        exact ueq z t ht.1.le) (entrance z hz) (hΔ z hz) (hΔ0 z hz) (mismatch z hz)
  have hcoord : |v z H 0-u z H 0| ≤ motion z-A.run.control.error := by
    have hh := (PiLp.norm_apply_le (v z H-u z H) 0).trans
      (hcomp H ⟨A.horizon.coe_nonneg,le_rfl⟩)
    simpa only [PiLp.sub_apply,Real.norm_eq_abs,add_sub_cancel_left,motion] using hh
  have hnative := (hs.2.2.2 z hz H ⟨A.horizon.coe_nonneg,le_rfl⟩).2
    (.inr (.inr (.inl (content 0,bval,q))))
  have hclose : |actual z-u z H 0| ≤ motion z := by
    rw [← verified z H 0] at hnative
    have hh := (abs_add_le (actual z-v z H 0) (v z H 0-u z H 0)).trans
      (add_le_add hnative hcoord)
    simpa only [sub_add_sub_cancel,add_sub_cancel] using hh
  have hfinite := (two_trace_finite_signs ha hb hlam heta htau hV.le
    (u z) (u0 z) (ueq z) A.horizon.coe_nonneg).1
  have hfull := two_trace_full_remainder ha hlam heta htau hV.le (u z) (u0 z) (ueq z)
  have htotal : |actual z-lead| ≤ B+tail+motion z := by
    have hh := (abs_add_le (actual z-u z H 0) (u z H 0-lead)).trans
      (add_le_add hclose hfinite)
    rw [sub_add_sub_cancel] at hh
    change |actual z-lead| ≤ motion z+(B+tail) at hh
    linarith only [hh]
  have hsigned := sign_of_margin htotal
  refine ⟨hfull,htotal,hsigned.1,hsigned.2,?_,?_⟩
  · intro haeq hbeq heeq hχ htime hm
    subst a; subst b; subst eta
    obtain ⟨limit,hl,hp,_⟩ := two_trace_numeric_signs hlam htau hV (Or.inr hχ)
      (u z) (u0 z) (ueq z)
    have hgood := (hp hχ).2
    rw [← htime] at hgood
    refine ⟨limit,hl,(hp hχ).1,?_⟩
    have hbnd := (abs_le.mp hclose).1
    linarith only [hbnd,hgood,hm]
  · intro haeq hbeq heeq hχ htime hm
    subst a; subst b; subst eta
    obtain ⟨limit,hl,_,hn⟩ := two_trace_numeric_signs hlam htau hV (Or.inl hχ)
      (u z) (u0 z) (ueq z)
    have hgood := (hn hχ).2
    rw [← htime] at hgood
    refine ⟨limit,hl,(hn hχ).1,?_⟩
    have hbnd := (abs_le.mp hclose).2
    linarith only [hbnd,hgood,hm]

end
end MindFormal

import MindFormal.Example.ReceptionExtension.Arithmetic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set
open scoped BigOperators

theorem initial_activity_drift (ε h : ℝ) (i : Fin 2) :
    assembledDrift (mind 0 ε h).drift inputBefore firstFocus start.val (.inr (.inl i))=
      (if i=0 then 6577/11034 else 2457/11034)-3/10 := by
  have ha : assembledDrift (mind 0 ε h).drift inputBefore firstFocus start.val (.inr (.inl i))=
      normalizedTarget 1 (1/20)
        (assembledInputs (mind 0 ε h).drift inputBefore firstFocus start.val) i-1/4 := by
    simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl]
    norm_num [mind,EquationInstance.drift,data,RationalMind.toInstance,start,mindActivity]
  rw [ha]
  fin_cases i <;> norm_num [normalizedTarget,pool,Fin.sum_univ_succ,(initial_inputs ε h).1]

theorem initial_trace_drift (ε h : ℝ) (i : Fin 2) :
    assembledDrift (mind 0 ε h).drift inputBefore firstFocus start.val
      (.inr (.inr (.inr (i,()))))=0 := by
  norm_num [assembledDrift,mind,EquationInstance.drift,RationalMind.toInstance,
    data,start,mindActivity,mindTrace]

/-- The direction is the complete initial vector field, including II;
the residual evaluates only its activity, value and trace components. -/
def initialLine (ε h t : ℝ) : MindState (Fin 2) 2 Unit Unit :=
  start.val+t • assembledDrift (mind 0 ε h).drift inputBefore firstFocus start.val

theorem residual_line (ε h t : ℝ) (b : Fin 2) :
    assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h t) () b=
      (if b=0 then 11/5 else 11/10)+
      (-1/4+t*(6577/11034-3/10))*((if b=0 then 1 else 1/2)+t*(17/40))+
      (-1/4+t*(2457/11034-3/10))*((if b=0 then 1 else 1/2)+t*(17/40)) := by
  have htrace (i) : mindTrace (initialLine ε h t) i=fun _ ↦ (1/4:ℝ) := by
    funext a
    cases a
    simp only [mindTrace,initialLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,initial_trace_drift]
    norm_num [start,data]
  have hact (i) : mindActivity (initialLine ε h t) i=
      1/4+t*((if i=0 then 6577/11034 else 2457/11034)-3/10) := by
    simp only [mindActivity,initialLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      initial_activity_drift]
    norm_num [start,data]
  have hval (i b) : mindValue (initialLine ε h t) i b ()=
      (if b=0 then 1 else 1/2)+t*(17/40) := by
    simp only [mindValue,initialLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,initial_value_drift]
    fin_cases b <;> norm_num [start,data]
  have hderiv (i) : (mind 0 ε h).drift.presenceDerivative
      (mindTrace (initialLine ε h t) i) ()=1 := by
    change (data.drift data_admissible).presenceDerivative _ _=1
    rw [data.presenceDerivative_eq data_admissible _ (by rw [htrace]; intro a; norm_num)]
    norm_num [data]
  have hpres (i) : (mind 0 ε h).drift.presence (mindTrace (initialLine ε h t) i)=1/4 := by
    rw [htrace]
    norm_num [mind,EquationInstance.drift,data,RationalMind.toInstance]
  have hpr (i) : assembledPresenceRate (mind 0 ε h).drift (initialLine ε h t) i=
      t*((if i=0 then 6577/11034 else 2457/11034)-3/10) := by
    unfold assembledPresenceRate
    simp only [Fintype.sum_unique,hderiv,one_mul]
    rw [hact,htrace]
    norm_num [mind,EquationInstance.drift,data,RationalMind.toInstance]
  have hrew : (mind 0 ε h).drift.reward inputBefore b=if b=0 then 11/5 else 11/10 := by
    change (∑ j : {i // i∈data.primary},(data.delivery b j.val:ℝ)*inputBefore j.val)=_
    fin_cases b <;> norm_num [data,inputBefore]
  have htau : (mind 0 ε h).drift.τ ()=1 := by
    norm_num [mind,EquationInstance.drift,data,RationalMind.toInstance]
  unfold assembledResidual
  simp_rw [hpr,hpres,hval]
  rw [hrew,htau]
  norm_num [Fin.sum_univ_succ]
  ring

/-- The source's exact old-input rate of total surprise. This checks
the full TD residual rather than treating the gain argument as a hold. -/
theorem initial_surprise_slope (ε h : ℝ) :
    HasDerivAt (fun t ↦
      |assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h t) () 0|+
      |assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h t) () 1|)
      (-7127/73560) 0 := by
  have hd (b : Fin 2) : HasDerivAt
      (fun t ↦ assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h t) () b)
      (((6577/11034-3/10)+(2457/11034-3/10))*(if b=0 then 1 else 1/2)-17/80) 0 := by
    simp_rw [residual_line]
    convert ((hasDerivAt_const (0:ℝ) (if b=0 then (11/5:ℝ) else 11/10)).add
      (((hasDerivAt_id (0:ℝ)).mul_const (6577/11034-3/10)).const_add (-1/4) |>.mul
        (((hasDerivAt_id (0:ℝ)).mul_const (17/40)).const_add (if b=0 then 1 else 1/2))))
      |>.add (((hasDerivAt_id (0:ℝ)).mul_const (2457/11034-3/10)).const_add (-1/4) |>.mul
        (((hasDerivAt_id (0:ℝ)).mul_const (17/40)).const_add (if b=0 then 1 else 1/2))) using 1
    · funext t
      dsimp
    · fin_cases b <;> norm_num
  have hp (b : Fin 2) : 0 <
      assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h 0) () b := by
    rw [residual_line]
    fin_cases b <;> norm_num
  have h0 := (hasDerivAt_abs_pos (hp 0)).comp (0:ℝ)
    (h := fun t : ℝ ↦ assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h t) () 0)
    (hd 0)
  have h1 := (hasDerivAt_abs_pos (hp 1)).comp (0:ℝ)
    (h := fun t : ℝ ↦ assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h t) () 1)
    (hd 1)
  convert h0.add h1 using 1
  · rfl
  · norm_num

/-- The selected gain is nonstationary in the complete initial flow
direction. Its derivative is strictly negative, as RV1.7 states. -/
theorem initial_gain_slope (ε h : ℝ) :
    HasDerivAt (fun t ↦ (mind 0 ε h).gain
      (fun _ b ↦ |assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h t) () b|))
      ((-7127/73560)/(1+51/20)^2) 0 ∧
      ((-7127/73560)/(1+51/20)^2:ℝ) < 0 := by
  have hs := initial_surprise_slope ε h
  have hz : (|assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h 0) () 0|+
      |assembledResidual (mind 0 ε h).drift inputBefore (initialLine ε h 0) () 1|)=(51/20:ℝ) := by
    rw [residual_line,residual_line]
    norm_num
  refine ⟨?_,by norm_num⟩
  have hg := (hs.div (hs.const_add 1) (by rw [hz]; norm_num)).const_add 1
  convert hg using 1
  · funext t
    simp [mind,PageFamily.gain,Saturation.ratio]
  · rw [hz]
    norm_num

end
end MindFormal.ReceptionExtension

import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-! VH3.2's held activity/trace switch and its complete leading credit.
Both value coordinates remain live in the remainder calculation. -/
namespace MindFormal
noncomputable section
open Set Real MeasureTheory Filter
open scoped BigOperators Topology

/-- The shared two-trace retention shape. -/
def twoTraceShape (lam t : ℝ) : ℝ := (1+lam*t)*exp (-lam*t)

theorem twoTraceShape_deriv (lam t : ℝ) :
    HasDerivAt (twoTraceShape lam) (-lam^2*t*exp (-lam*t)) t := by
  change HasDerivAt (fun s ↦ (1+lam*s)*exp (-lam*s)) _ t
  have h := (((hasDerivAt_id t).const_mul lam).const_add 1).mul
    (((hasDerivAt_id t).const_mul (-lam)).exp)
  exact h.congr_deriv (by dsimp; ring)

/-- C2 is a verified activity and D4 continuation, with the printed entrance
and targets, without a reset between pulses. -/
theorem two_trace_comparison (a b lam t : ℝ) :
    (a*exp (-lam*0)=a ∧ b*(1-exp (-lam*0))=0 ∧
      a*twoTraceShape lam 0=a ∧ b*(1-twoTraceShape lam 0)=0) ∧
    HasDerivAt (fun s ↦ a*exp (-lam*s)) (lam*(0-a*exp (-lam*t))) t ∧
    HasDerivAt (fun s ↦ b*(1-exp (-lam*s)))
      (lam*(b-b*(1-exp (-lam*t)))) t ∧
    HasDerivAt (fun s ↦ a*twoTraceShape lam s)
      (lam*(a*exp (-lam*t)-a*twoTraceShape lam t)) t ∧
    HasDerivAt (fun s ↦ b*(1-twoTraceShape lam s))
      (lam*(b*(1-exp (-lam*t))-b*(1-twoTraceShape lam t))) t := by
  refine ⟨by simp [twoTraceShape],?_,?_,?_,?_⟩
  · convert ((((hasDerivAt_id t).const_mul (-lam)).exp).const_mul a) using 1 <;>
      first | rfl | (dsimp; ring)
  · convert (((((hasDerivAt_id t).const_mul (-lam)).exp).const_sub 1).const_mul b)
      using 1 <;> first | rfl | (dsimp; ring)
  · convert (twoTraceShape_deriv lam t).const_mul a using 1
    dsimp [twoTraceShape]
    ring
  · convert ((twoTraceShape_deriv lam t).const_sub 1).const_mul b using 1
    dsimp [twoTraceShape]
    ring

private theorem moment_integrable (n : ℕ) {c : ℝ} (hc : 0<c) :
    IntegrableOn (fun t : ℝ ↦ t^n*exp (-c*t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := (n:ℝ)) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by norm_num) hc
  simpa only [Real.rpow_natCast,Real.rpow_one] using h

private theorem exp_moment (n : ℕ) {c : ℝ} (hc : 0<c) :
    (∫ t : ℝ in Ioi 0,t^n*exp (-c*t)) = (n.factorial:ℝ)/c^(n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1)
    (by positivity) hc
  simp_rw [add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at h
  rw [show (n:ℝ)+1=((n+1:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast] at h
  simpa [neg_mul,one_div,inv_pow,div_eq_mul_inv,mul_comm] using h

/-- The two improper integrals which determine the leading credit are
computed from exponential moments; no leading coefficient is supplied. -/
theorem two_trace_leading_integrals {a b lam : ℝ} (hlam : 0<lam) :
    (IntegrableOn (fun t : ℝ ↦ (a*twoTraceShape lam t)*
        (b*lam^2*t*exp (-lam*t))) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ (a*twoTraceShape lam t)*
        (b*(1-twoTraceShape lam t))) (Ioi 0)) ∧
    ((∫ t : ℝ in Ioi 0,(a*twoTraceShape lam t)*
      (b*lam^2*t*exp (-lam*t)))=a*b/2 ∧
    (∫ t : ℝ in Ioi 0,(a*twoTraceShape lam t)*
      (b*(1-twoTraceShape lam t)))=3*a*b/(4*lam)) := by
  have hc : 0<2*lam := by positivity
  have h0 := moment_integrable 0 hlam
  have h1 := moment_integrable 1 hlam
  have h02 := moment_integrable 0 hc
  have h12 := moment_integrable 1 hc
  have h22 := moment_integrable 2 hc
  have he t : exp (-lam*t)*exp (-lam*t)=exp (-(2*lam)*t) := by
    rw [← exp_add]; congr 1; ring
  have eq1 : (fun t : ℝ ↦ (a*twoTraceShape lam t)*(b*lam^2*t*exp (-lam*t)))=
      fun t ↦ a*b*lam^2*(t*exp (-(2*lam)*t)+lam*(t^2*exp (-(2*lam)*t))) := by
    funext t
    dsimp [twoTraceShape]
    calc
      _ = a*b*lam^2*(t+lam*t^2)*(exp (-lam*t)*exp (-lam*t)) := by ring
      _ = _ := by rw [he]; ring
  have eq2 : (fun t : ℝ ↦ (a*twoTraceShape lam t)*(b*(1-twoTraceShape lam t)))=
      fun t ↦ a*b*((exp (-lam*t)+lam*(t*exp (-lam*t)))-
        (exp (-(2*lam)*t)+2*lam*(t*exp (-(2*lam)*t))+
          lam^2*(t^2*exp (-(2*lam)*t)))) := by
    funext t
    dsimp [twoTraceShape]
    calc
      _ = a*b*((1+lam*t)*exp (-lam*t)-
        (1+2*lam*t+lam^2*t^2)*(exp (-lam*t)*exp (-lam*t))) := by ring
      _ = _ := by rw [he]; ring
  have hint1 : IntegrableOn (fun t ↦ t*exp (-(2*lam)*t)) (Ioi (0:ℝ)) := by
    simpa using h12
  have hint2 : IntegrableOn (fun t ↦ exp (-(2*lam)*t)) (Ioi (0:ℝ)) := by
    simpa using h02
  have hint0 : IntegrableOn (fun t ↦ exp (-lam*t)) (Ioi (0:ℝ)) := by
    simpa using h0
  have hint3 : IntegrableOn (fun t ↦ t*exp (-lam*t)) (Ioi (0:ℝ)) := by
    simpa using h1
  have hm0 : (∫ t : ℝ in Ioi 0,exp (-lam*t))=1/lam := by
    simpa using exp_moment 0 hlam
  have hm1 : (∫ t : ℝ in Ioi 0,t*exp (-lam*t))=1/lam^2 := by
    simpa using exp_moment 1 hlam
  have hm02 : (∫ t : ℝ in Ioi 0,exp (-(2*lam)*t))=1/(2*lam) := by
    simpa using exp_moment 0 hc
  have hm12 : (∫ t : ℝ in Ioi 0,t*exp (-(2*lam)*t))=1/(2*lam)^2 := by
    simpa using exp_moment 1 hc
  have hm22 : (∫ t : ℝ in Ioi 0,t^2*exp (-(2*lam)*t))=2/(2*lam)^3 := by
    simpa using exp_moment 2 hc
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [eq1]
    exact (hint1.add (h22.const_mul lam)).const_mul _
  · rw [eq2]
    exact ((hint0.add (hint3.const_mul lam)).sub
      ((hint2.add (hint1.const_mul (2*lam))).add (h22.const_mul (lam^2)))).const_mul _
  constructor
  · rw [eq1,integral_const_mul,integral_add hint1 (h22.const_mul lam),
      integral_const_mul,hm12,hm22]
    field_simp
    ring
  · have hz : (∫ t : ℝ in Ioi 0,
        exp (-lam*t)+lam*(t*exp (-lam*t))-
          (exp (-(2*lam)*t)+2*lam*(t*exp (-(2*lam)*t))+
            lam^2*(t^2*exp (-(2*lam)*t)))) =
        (∫ t : ℝ in Ioi 0,exp (-lam*t))+lam*(∫ t : ℝ in Ioi 0,t*exp (-lam*t))-
          ((∫ t : ℝ in Ioi 0,exp (-(2*lam)*t))+
            2*lam*(∫ t : ℝ in Ioi 0,t*exp (-(2*lam)*t))+
            lam^2*(∫ t : ℝ in Ioi 0,t^2*exp (-(2*lam)*t))) := by
      have hs := integral_sub (hint0.add (hint3.const_mul lam))
        ((hint2.add (hint1.const_mul (2*lam))).add (h22.const_mul (lam^2)))
      have ha := integral_add hint0 (hint3.const_mul lam)
      have hb := integral_add (hint2.add (hint1.const_mul (2*lam))) (h22.const_mul (lam^2))
      have hcc := integral_add hint2 (hint1.const_mul (2*lam))
      simp only [Pi.add_apply,integral_const_mul] at hs ha hb hcc
      simpa only [ha,hb,hcc,integral_const_mul] using hs
    rw [eq2,integral_const_mul,hz,hm0,hm1,hm02,hm12,hm22]
    field_simp
    ring


/-- The trace retention stays between zero and one after the switch. -/
theorem twoTraceShape_bounds {lam t : ℝ} (hlam : 0  ≤  lam) (ht : 0  ≤  t) :
    twoTraceShape lam t  ∈  Icc (0:ℝ) 1 := by
  have hz : 0  ≤  lam*t := mul_nonneg hlam ht
  have he : exp (lam*t)*exp (-lam*t)=1 := by rw [← exp_add]; simp
  refine ⟨mul_nonneg (by linarith) (exp_pos _).le,?_⟩
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (lam*t)) (exp_pos (-lam*t)).le
  change (1+lam*t)*exp (-lam*t)  ≤  1
  nlinarith only [hh,he]

/-- The two-dimensional complete comparison presence and its derivative. -/
def twoTracePresence (a b lam t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a*twoTraceShape lam t,b*(1-twoTraceShape lam t)]

def twoTraceVelocity (a b lam t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (lam^2*t*exp (-lam*t)) • WithLp.toLp 2 ![-a,b]

/-- The exact S0 bounds used in the printed remainder, retaining both traces. -/
theorem two_trace_norms (a b : ℝ) {lam t : ℝ} (hlam : 0  ≤  lam) (ht : 0  ≤  t) :
    ‖twoTracePresence a b lam t‖  ≤  sqrt (a^2+b^2) ∧
    ‖twoTraceVelocity a b lam t‖=sqrt (a^2+b^2)*(lam^2*t*exp (-lam*t)) := by
  have hf := twoTraceShape_bounds hlam ht
  have hf2 : (twoTraceShape lam t)^2  ≤  1 := by nlinarith [hf.1,hf.2]
  have hg2 : (1-twoTraceShape lam t)^2  ≤  1 := by nlinarith [hf.1,hf.2]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq]
    simp only [twoTracePresence,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hf2 (sq_nonneg a),
      mul_le_mul_of_nonneg_left hg2 (sq_nonneg b)]
  · rw [twoTraceVelocity,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hn : ‖(WithLp.toLp 2 ![-a,b] : EuclideanSpace ℝ (Fin 2))‖=sqrt (a^2+b^2) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [hn,mul_comm]

/-- Energy estimate for the complete homogeneous III comparison. The
negative discount term is retained; neither value is frozen. -/
theorem two_trace_value_bound {a b lam eta tau V : ℝ}
    (hlam : 0<lam) (heta : 0  ≤  eta) (htau : 0<tau) (hV : 0  ≤  V)
    (v : ℝ → EuclideanSpace ℝ (Fin 2))
    (v0 : v 0=WithLp.toLp 2 ![0,V])
    (equation : ∀ t  ∈  Ici (0:ℝ),HasDerivAt v
      ((eta*(inner ℝ (twoTraceVelocity a b lam t) (v t)-
        inner ℝ (twoTracePresence a b lam t) (v t)/tau)) • twoTracePresence a b lam t) t) :
    ∀ t  ∈  Ici (0:ℝ),‖v t‖  ≤  V*exp (eta*(a^2+b^2)) := by
  let S := a^2+b^2
  let f := twoTraceShape lam
  let k := fun t : ℝ ↦ lam^2*t*exp (-lam*t)
  let Q := fun t : ℝ ↦ ‖v t‖^2*exp (-2*eta*S*(1-f t))
  have hvc : ContinuousOn v (Ici (0:ℝ)) := fun t ht ↦
    (equation t ht).continuousAt.continuousWithinAt
  have hcross t (ht : t  ∈  Ici (0:ℝ)) :
      inner ℝ (v t) (twoTracePresence a b lam t)*
        inner ℝ (twoTraceVelocity a b lam t) (v t)  ≤  S*k t*‖v t‖^2 := by
    have hn := two_trace_norms a b hlam.le ht
    have hCC : ‖twoTracePresence a b lam t‖*‖twoTraceVelocity a b lam t‖  ≤  S*k t := by
      rw [hn.2]
      have hk0 : 0 ≤ k t := mul_nonneg (mul_nonneg (sq_nonneg lam) ht) (exp_pos _).le
      have h := mul_le_mul_of_nonneg_right hn.1 (mul_nonneg (sqrt_nonneg S) hk0)
      have hs : sqrt S*sqrt S=S := Real.mul_self_sqrt (by dsimp [S]; positivity)
      change ‖twoTracePresence a b lam t‖*(sqrt S*k t) ≤ S*k t
      calc
        _  ≤  sqrt S*(sqrt S*k t) := h
        _ = _ := by rw [← mul_assoc,hs]
    calc
      _   ≤   |inner ℝ (v t) (twoTracePresence a b lam t)| *
          |inner ℝ (twoTraceVelocity a b lam t) (v t)| := by rw [← abs_mul]; exact le_abs_self _
      _   ≤   (‖v t‖*‖twoTracePresence a b lam t‖)*
          (‖twoTraceVelocity a b lam t‖*‖v t‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
      _ = (‖twoTracePresence a b lam t‖*‖twoTraceVelocity a b lam t‖)*‖v t‖^2 := by ring
      _   ≤   _ := mul_le_mul_of_nonneg_right hCC (sq_nonneg _)
  have hQ t (ht : t  ∈  Ici (0:ℝ)) : ∃ d,HasDerivAt Q d t ∧ d  ≤  0 := by
    have hd := ((equation t ht).norm_sq).mul
      ((((twoTraceShape_deriv lam t).const_sub 1).const_mul (-2*eta*S)).exp)
    refine ⟨_,hd,?_⟩
    have hc := hcross t ht
    have hs : 0  ≤  (inner ℝ (v t) (twoTracePresence a b lam t))^2/tau := by positivity
    rw [real_inner_smul_right]
    simp_rw [real_inner_comm (twoTracePresence a b lam t) (v t)]
    dsimp [f,k] at hc ⊢
    have he := exp_pos (-2*eta*S*(1-twoTraceShape lam t))
    have hmain := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) heta)
    have hdiscount := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)  ≤  2) heta) hs
    calc
      _ = (2*eta*(inner ℝ (v t) (twoTracePresence a b lam t)*
            inner ℝ (twoTraceVelocity a b lam t) (v t)-
              S*(lam^2*t*exp (-lam*t))*‖v t‖^2)-
            2*eta*((inner ℝ (v t) (twoTracePresence a b lam t))^2/tau))*
          exp (-2*eta*S*(1-twoTraceShape lam t)) := by
        rw [real_inner_comm (twoTracePresence a b lam t) (v t)]
        ring
      _  ≤  0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hmain,hdiscount]) he.le
  have hanti : AntitoneOn Q (Ici (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · apply (hvc.norm.pow 2).mul
      dsimp [f,twoTraceShape]
      fun_prop
    · intro t ht
      exact (hQ t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,hd,hle⟩ := hQ t (interior_subset ht)
      rwa [hd.deriv]
  intro t ht
  have hstart : Q 0=V^2 := by
    dsimp [Q,f]
    rw [v0]
    simp [twoTraceShape,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have henergy := hanti (show (0:ℝ)  ∈  Ici 0 from Set.mem_Ici.mpr le_rfl) ht ht
  rw [hstart] at henergy
  have hf := twoTraceShape_bounds hlam.le ht
  have hS : 0  ≤  S := by dsimp [S]; positivity
  have hscale : ‖v t‖^2  ≤  V^2*exp (2*eta*S*(1-f t)) := by
    have hh := mul_le_mul_of_nonneg_right henergy (exp_pos (2*eta*S*(1-f t))).le
    have hinv : exp (-2*eta*S*(1-f t))*exp (2*eta*S*(1-f t))=1 := by
      rw [← exp_add]; ring_nf; simp
    dsimp [Q] at hh
    nlinarith only [hh,hinv]
  have hmon : exp (2*eta*S*(1-f t))  ≤  exp (2*eta*S) := by
    apply exp_le_exp.mpr
    have := mul_nonneg (mul_nonneg heta hS) hf.1
    dsimp [f] at this ⊢
    nlinarith
  change ‖v t‖ ≤ V*exp (eta*S)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hV (exp_pos _).le)).mp
  rw [mul_pow]
  have heq : (exp (eta*S))^2=exp (2*eta*S) := by
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [heq]
  exact hscale.trans (mul_le_mul_of_nonneg_left hmon (sq_nonneg V))

/-- Cauchy--Schwarz bound on the complete discounted forecast. -/
theorem homogeneous_forecast_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C D v : E) {tau : ℝ} (ht : 0<tau) :
    |inner ℝ D v-inner ℝ C v/tau| ≤ (‖D‖+‖C‖/tau)*‖v‖ := by
  calc
    _ ≤ |inner ℝ D v|+|inner ℝ C v/tau| := abs_sub _ _
    _ = |inner ℝ D v|+|inner ℝ C v|/tau := by rw [abs_div,abs_of_pos ht]
    _ ≤ ‖D‖*‖v‖+(‖C‖*‖v‖)/tau := add_le_add (abs_real_inner_le_norm _ _)
      (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) ht.le)
    _ = _ := by ring

/-- The complete homogeneous writer's speed retains discount and every
continuing cross-coordinate forecast. -/
theorem homogeneous_credit_speed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C D v : E) {eta tau : ℝ} (he : 0 ≤ eta) (ht : 0<tau) :
    ‖(eta*(inner ℝ D v-inner ℝ C v/tau)) • C‖ ≤
      eta*‖C‖*(‖D‖+‖C‖/tau)*‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg he]
  have hh := mul_le_mul_of_nonneg_left (homogeneous_forecast_bound C D v ht) he
  have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg C)
  nlinarith only [hh']

/-- Integrating the full writer yields the first-order displacement used
inside C3's second-order correction, on every finite interval. -/
theorem two_trace_displacement {a b lam eta tau V : ℝ}
    (hlam : 0<lam) (heta : 0 ≤ eta) (htau : 0<tau) (hV : 0 ≤ V)
    (v : ℝ → EuclideanSpace ℝ (Fin 2))
    (v0 : v 0=WithLp.toLp 2 ![0,V])
    (equation : ∀ t ∈ Ici (0:ℝ),HasDerivAt v
      ((eta*(inner ℝ (twoTraceVelocity a b lam t) (v t)-
        inner ℝ (twoTracePresence a b lam t) (v t)/tau)) • twoTracePresence a b lam t) t) :
    ∀ t ∈ Ici (0:ℝ),‖v t-v 0‖ ≤ 
      eta*V*exp (eta*(a^2+b^2))*(a^2+b^2)*(1+t/tau) := by
  let S := a^2+b^2
  let k := fun t : ℝ ↦ lam^2*t*exp (-lam*t)
  let B := eta*V*exp (eta*S)*S
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : sqrt S*sqrt S=S := Real.mul_self_sqrt hS
  have hv := two_trace_value_bound hlam heta htau hV v v0 equation
  intro t ht
  have hkint : (∫ s in (0:ℝ)..t,k s)=1-twoTraceShape lam t := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s (_ : s ∈ uIcc (0:ℝ) t) ↦ (twoTraceShape_deriv lam s).neg)
      ((by fun_prop : Continuous (fun s : ℝ ↦ -(-lam^2*s*exp (-lam*s)))).intervalIntegrable _ _)
    have hh : (fun s : ℝ ↦ -(-lam^2*s*exp (-lam*s)))=k := by funext s; dsimp [k]; ring
    rw [hh] at he
    change (∫ s in (0:ℝ)..t,k s)= -twoTraceShape lam t- -twoTraceShape lam 0 at he
    simpa [twoTraceShape,sub_eq_add_neg,add_comm] using he
  have hspeed s (hs0 : s ∈ Ici (0:ℝ)) : ‖deriv v s‖ ≤ B*(k s+1/tau) := by
    rw [(equation s hs0).deriv]
    have hn := two_trace_norms a b hlam.le hs0
    have hk : 0 ≤ k s := mul_nonneg (mul_nonneg (sq_nonneg lam) hs0) (exp_pos _).le
    have hcoef : ‖twoTracePresence a b lam s‖*
        (‖twoTraceVelocity a b lam s‖+‖twoTracePresence a b lam s‖/tau) ≤ S*(k s+1/tau) := by
      rw [hn.2]
      calc
        _  ≤  sqrt S*(sqrt S*k s+sqrt S/tau) :=
          mul_le_mul hn.1 (by
            change sqrt S*k s+‖twoTracePresence a b lam s‖/tau ≤ sqrt S*k s+sqrt S/tau
            exact add_le_add_right (div_le_div_of_nonneg_right hn.1 htau.le) _)
            (by positivity) (sqrt_nonneg S)
        _ = _ := by
          calc
            _ = (sqrt S*sqrt S)*(k s+1/tau) := by ring
            _ = _ := by rw [hs]
    calc
      _  ≤  eta*(‖twoTracePresence a b lam s‖*
          (‖twoTraceVelocity a b lam s‖+‖twoTracePresence a b lam s‖/tau))*‖v s‖ := by
        simpa only [mul_assoc] using homogeneous_credit_speed
          (twoTracePresence a b lam s) (twoTraceVelocity a b lam s) (v s) heta htau
      _  ≤  eta*(S*(k s+1/tau))*(V*exp (eta*S)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcoef heta) (hv s hs0)
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [B]; ring
  have hbint : IntervalIntegrable (fun s ↦ B*(k s+1/tau)) volume 0 t := by
    exact (by dsimp [k]; fun_prop : Continuous (fun s ↦ B*(k s+1/tau))).intervalIntegrable _ _
  have hi := norm_sub_le_integral_of_norm_deriv_le_of_le ht
    (fun s hs0 ↦ (equation s hs0.1).continuousAt.continuousWithinAt)
    (fun s hs0 ↦ (equation s hs0.1.le).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun s hs0 ↦ hspeed s hs0.1.le) hbint
  have hvint : (∫ s in (0:ℝ)..t,B*(k s+1/tau))=B*(1-twoTraceShape lam t+t/tau) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      ((by dsimp [k]; fun_prop : Continuous k).intervalIntegrable _ _)
      intervalIntegrable_const,hkint]
    simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    ring
  rw [hvint] at hi
  exact hi.trans (by
    change B*(1-twoTraceShape lam t+t/tau) ≤ B*(1+t/tau)
    exact mul_le_mul_of_nonneg_left (by linarith [(twoTraceShape_bounds hlam.le ht).1]) hB)

/-- The exact scalar majorant left by the full two-coordinate writer. -/
def twoTraceErrorShape (lam tau t : ℝ) : ℝ :=
  twoTraceShape lam t*(lam^2*t*exp (-lam*t)+1/tau)*(1+t/tau)

/-- Evaluation of the entire C3 majorant, including every discount term. -/
theorem two_trace_error_integral {lam tau : ℝ} (hlam : 0<lam) (htau : 0<tau) :
    IntegrableOn (twoTraceErrorShape lam tau) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0,twoTraceErrorShape lam tau t)=
        1/2+21/(8*(lam*tau))+3/(lam*tau)^2 := by
  have hc : 0<2*lam := by positivity
  let p := fun (n : ℕ) (c : ℝ) (t : ℝ) ↦ t^n*exp (-c*t)
  have hi (n : ℕ) {c : ℝ} (hc : 0<c) : IntegrableOn (p n c) (Ioi 0) :=
    moment_integrable n hc
  have he t : exp (-lam*t)*exp (-lam*t)=exp (-(2*lam)*t) := by
    rw [← exp_add]; congr 1; ring
  have hexpand : twoTraceErrorShape lam tau = fun t ↦
      lam^2*p 1 (2*lam) t+(lam^3+lam^2/tau)*p 2 (2*lam) t+
      (lam^3/tau)*p 3 (2*lam) t+(1/tau)*p 0 lam t+
      (lam/tau+1/tau^2)*p 1 lam t+(lam/tau^2)*p 2 lam t := by
    funext t
    dsimp [twoTraceErrorShape,twoTraceShape,p]
    calc
      _ = (lam^2*t+(lam^3+lam^2/tau)*t^2+(lam^3/tau)*t^3)*
          (exp (-lam*t)*exp (-lam*t))+
          (1/tau+(lam/tau+1/tau^2)*t+(lam/tau^2)*t^2)*exp (-lam*t) := by ring
      _ = _ := by rw [he]; ring
  have h1 := (hi 1 hc).const_mul (lam^2)
  have h2 := (hi 2 hc).const_mul (lam^3+lam^2/tau)
  have h3 := (hi 3 hc).const_mul (lam^3/tau)
  have h4 := (hi 0 hlam).const_mul (1/tau)
  have h5 := (hi 1 hlam).const_mul (lam/tau+1/tau^2)
  have h6 := (hi 2 hlam).const_mul (lam/tau^2)
  rw [hexpand]
  refine ⟨((((h1.add h2).add h3).add h4).add h5).add h6,?_⟩
  have e12 := integral_add h1 h2
  have e13 := integral_add (h1.add h2) h3
  have e14 := integral_add ((h1.add h2).add h3) h4
  have e15 := integral_add (((h1.add h2).add h3).add h4) h5
  have e16 := integral_add ((((h1.add h2).add h3).add h4).add h5) h6
  simp only [Pi.add_apply] at e12 e13 e14 e15 e16
  rw [e16,e15,e14,e13,e12]
  simp only [integral_const_mul]
  change lam^2*(∫ t : ℝ in Ioi 0,t^1*exp (-(2*lam)*t))+
    (lam^3+lam^2/tau)*(∫ t : ℝ in Ioi 0,t^2*exp (-(2*lam)*t))+
    (lam^3/tau)*(∫ t : ℝ in Ioi 0,t^3*exp (-(2*lam)*t))+
    (1/tau)*(∫ t : ℝ in Ioi 0,t^0*exp (-lam*t))+
    (lam/tau+1/tau^2)*(∫ t : ℝ in Ioi 0,t^1*exp (-lam*t))+
    (lam/tau^2)*(∫ t : ℝ in Ioi 0,t^2*exp (-lam*t))=_
  rw [exp_moment 1 hc,exp_moment 2 hc,exp_moment 3 hc,
    exp_moment 0 hlam,exp_moment 1 hlam,exp_moment 2 hlam]
  norm_num
  field_simp
  ring

/-- The instantaneous precursor credit is a coordinate of complete III. -/
def twoTraceCredit (a b lam eta tau : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  eta*(a*twoTraceShape lam t)*
    (inner ℝ (twoTraceVelocity a b lam t) (v t)-
      inner ℝ (twoTracePresence a b lam t) (v t)/tau)


/-- The first bank coordinate frozen only inside the leading integral
produces the stated coefficient; the actual writer is never frozen. -/
theorem two_trace_leading_credit {a b lam eta tau V : ℝ}
    (hlam : 0<lam) (htau : 0<tau) :
    IntegrableOn (twoTraceCredit a b lam eta tau
      (fun _ ↦ WithLp.toLp 2 ![0,V])) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0,twoTraceCredit a b lam eta tau
      (fun _ ↦ WithLp.toLp 2 ![0,V]) t)=eta*a*b*V*(2*lam*tau-3)/(4*lam*tau) := by
  have hp := two_trace_leading_integrals (a := a) (b := b) hlam
  have heq : twoTraceCredit a b lam eta tau (fun _ ↦ WithLp.toLp 2 ![0,V]) =
      fun t ↦ eta*V*((a*twoTraceShape lam t)*(b*lam^2*t*exp (-lam*t))-
        (a*twoTraceShape lam t)*(b*(1-twoTraceShape lam t))/tau) := by
    funext t
    simp [twoTraceCredit,twoTracePresence,twoTraceVelocity,PiLp.inner_apply,
      Fin.sum_univ_two]
    ring
  rw [heq]
  refine ⟨(hp.1.1.sub (hp.1.2.div_const tau)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hp.1.1 (hp.1.2.div_const tau),
    integral_div,hp.2.1,hp.2.2]
  field_simp
  ring

/-- Pointwise C3 correction from continuing learning, with the printed
second-order coefficient and no value coordinate held. -/
theorem two_trace_remainder_pointwise {a b lam eta tau V : ℝ}
    (ha : 0<a) (hlam : 0<lam) (heta : 0 ≤ eta) (htau : 0<tau) (hV : 0 ≤ V)
    (v : ℝ → EuclideanSpace ℝ (Fin 2))
    (v0 : v 0=WithLp.toLp 2 ![0,V])
    (equation : ∀ t ∈ Ici (0:ℝ),HasDerivAt v
      ((eta*(inner ℝ (twoTraceVelocity a b lam t) (v t)-
        inner ℝ (twoTracePresence a b lam t) (v t)/tau)) • twoTracePresence a b lam t) t) :
    ∀ t ∈ Ici (0:ℝ),
      |twoTraceCredit a b lam eta tau v t-
        twoTraceCredit a b lam eta tau (fun _ ↦ WithLp.toLp 2 ![0,V]) t| ≤
      eta^2*V*exp (eta*(a^2+b^2))*(a^2+b^2)*a*sqrt (a^2+b^2)*
        twoTraceErrorShape lam tau t := by
  intro t ht
  let S := a^2+b^2
  let f := twoTraceShape lam t
  let k := lam^2*t*exp (-lam*t)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hf : 0 ≤ f := (twoTraceShape_bounds hlam.le ht).1
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (sq_nonneg lam) ht) (exp_pos _).le
  have hn := two_trace_norms a b hlam.le ht
  have hc : ‖twoTraceVelocity a b lam t‖+‖twoTracePresence a b lam t‖/tau ≤
      sqrt S*(k+1/tau) := by
    rw [hn.2]
    calc
      _ ≤ sqrt S*k+sqrt S/tau :=
        add_le_add_right (div_le_div_of_nonneg_right hn.1 htau.le) _
      _ = _ := by ring
  have hd := two_trace_displacement hlam heta htau hV v v0 equation t ht
  have hforecast := homogeneous_forecast_bound (twoTracePresence a b lam t)
    (twoTraceVelocity a b lam t) (v t-v 0) htau
  have hdiff : twoTraceCredit a b lam eta tau v t-
      twoTraceCredit a b lam eta tau (fun _ ↦ WithLp.toLp 2 ![0,V]) t=
      eta*(a*f)*(inner ℝ (twoTraceVelocity a b lam t) (v t-v 0)-
        inner ℝ (twoTracePresence a b lam t) (v t-v 0)/tau) := by
    rw [v0]
    simp only [twoTraceCredit,inner_sub_right]
    dsimp [f]
    ring
  rw [hdiff,abs_mul,abs_of_nonneg (mul_nonneg heta (mul_nonneg ha.le hf))]
  calc
    _ ≤ eta*(a*f)*((‖twoTraceVelocity a b lam t‖+
        ‖twoTracePresence a b lam t‖/tau)*‖v t-v 0‖) :=
      mul_le_mul_of_nonneg_left hforecast (by positivity)
    _ ≤ eta*(a*f)*(sqrt S*(k+1/tau)*
        (eta*V*exp (eta*S)*S*(1+t/tau))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hc hd (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by dsimp [twoTraceErrorShape,S,f,k]; ring


/-- The precursor's finite endpoint is the integral of the complete III
credit. This is reused for both improper and finite error estimates. -/
theorem two_trace_coordinate_integral {a b lam eta tau V H : ℝ}
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) (v0 : v 0=WithLp.toLp 2 ![0,V])
    (equation : ∀ t ∈ Ici (0:ℝ),HasDerivAt v
      ((eta*(inner ℝ (twoTraceVelocity a b lam t) (v t)-
        inner ℝ (twoTracePresence a b lam t) (v t)/tau)) • twoTracePresence a b lam t) t)
    (hH : 0 ≤ H) : v H 0=∫ t in (0:ℝ)..H,twoTraceCredit a b lam eta tau v t := by
  let credit := twoTraceCredit a b lam eta tau v
  let pr : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0
  have hcoord t (ht : 0 ≤ t) : HasDerivAt (fun t ↦ v t 0) (credit t) t := by
    have hd := pr.hasFDerivAt.comp_hasDerivAt t (equation t ht)
    convert hd using 1
    · rfl
    · dsimp [pr,credit,twoTraceCredit,twoTracePresence]
      ring
  have hfc : ContinuousOn credit (Ici 0) := by
    intro t ht
    have hv : ContinuousAt v t := (equation t ht).continuousAt
    apply ContinuousAt.continuousWithinAt
    dsimp [credit]
    unfold twoTraceCredit
    dsimp [twoTracePresence,twoTraceVelocity,twoTraceShape]
    fun_prop
  have hsub : uIcc (0:ℝ) H ⊆ Ici 0 := by
    rw [uIcc_of_le hH]
    exact fun s hs ↦ hs.1
  have hfi : IntervalIntegrable credit volume 0 H := (hfc.mono hsub).intervalIntegrable
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hcoord s (hsub hs)) hfi
  have hzero : v 0 0=0 := by rw [v0]; rfl
  simpa only [hzero,sub_zero] using hi.symm


set_option maxHeartbeats 2000000 in
-- The improper remainder uses several vector and exponential integral estimates.
/-- C3 for the full continuing writer: the precursor limit exists and
its difference from the computed leading credit has the explicit bound. -/
theorem two_trace_full_remainder {a b lam eta tau V : ℝ}
    (ha : 0<a) (hlam : 0<lam) (heta : 0 ≤ eta) (htau : 0<tau) (hV : 0 ≤ V)
    (v : ℝ → EuclideanSpace ℝ (Fin 2))
    (v0 : v 0=WithLp.toLp 2 ![0,V])
    (equation : ∀ t ∈ Ici (0:ℝ),HasDerivAt v
      ((eta*(inner ℝ (twoTraceVelocity a b lam t) (v t)-
        inner ℝ (twoTracePresence a b lam t) (v t)/tau)) • twoTracePresence a b lam t) t) :
    ∃ remainder : ℝ,
      Tendsto (fun t ↦ v t 0) atTop
        (𝓝 (eta*a*b*V*(2*lam*tau-3)/(4*lam*tau)+remainder)) ∧
      |remainder| ≤ eta^2*V*exp (eta*(a^2+b^2))*(a^2+b^2)*a*sqrt (a^2+b^2)*
        (1/2+21/(8*(lam*tau))+3/(lam*tau)^2) := by
  let credit := twoTraceCredit a b lam eta tau v
  let leading := twoTraceCredit a b lam eta tau (fun _ ↦ WithLp.toLp 2 ![0,V])
  let R := fun t ↦ credit t-leading t
  let B := eta^2*V*exp (eta*(a^2+b^2))*(a^2+b^2)*a*sqrt (a^2+b^2)
  have hm := two_trace_error_integral hlam htau
  have hL := two_trace_leading_credit (a := a) (b := b) (eta := eta) (V := V) hlam htau
  have hbound := two_trace_remainder_pointwise ha hlam heta htau hV v v0 equation
  have hRc : ContinuousOn R (Ioi 0) := by
    intro t ht
    have hv : ContinuousAt v t := (equation t (show 0 ≤ t from le_of_lt ht)).continuousAt
    apply ContinuousAt.continuousWithinAt
    dsimp [R,credit,leading,twoTraceCredit,twoTracePresence,twoTraceVelocity,twoTraceShape]
    fun_prop
  have hRi : IntegrableOn R (Ioi 0) := (hm.1.const_mul B).mono'
    (hRc.aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [Real.norm_eq_abs] using hbound t (show 0 ≤ t from le_of_lt ht))
  have hci : IntegrableOn credit (Ioi 0) := by
    have hh := hRi.add hL.1
    convert hh using 1
    funext t
    dsimp [R,credit,leading]
    ring
  have hFTC t (ht : 0 ≤ t) : v t 0=∫ s in (0:ℝ)..t,credit s :=
    two_trace_coordinate_integral v v0 equation ht
  have hlimit : Tendsto (fun t ↦ v t 0) atTop (𝓝 (∫ t in Ioi (0:ℝ),credit t)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hci tendsto_id).congr'
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht ↦ (hFTC t ht).symm)
  have hdecomp : (∫ t in Ioi (0:ℝ),credit t)=
      eta*a*b*V*(2*lam*tau-3)/(4*lam*tau)+(∫ t in Ioi (0:ℝ),R t) := by
    have hh := integral_sub hci hL.1
    change (∫ t in Ioi (0:ℝ),R t)=_ at hh
    rw [hL.2] at hh
    linarith only [hh]
  refine ⟨∫ t in Ioi (0:ℝ),R t,hdecomp ▸ hlimit,?_⟩
  have hi := norm_integral_le_of_norm_le (f := R) (hm.1.const_mul B) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs] using hbound t (show 0 ≤ t from le_of_lt ht))
  rw [integral_const_mul,hm.2,Real.norm_eq_abs] at hi
  exact hi


/-- The source's two numerical remainder controls, with rational bounds
on the exponential and square root checked rather than rounded. -/
theorem two_trace_numeric_controls :
    let S : ℝ := (1/10)^2+(1/10)^2
    let B := fun χ : ℝ ↦ (1/1000)^2*Real.exp ((1/1000)*S)*S*(1/10)*sqrt S*
      (1/2+21/(8*χ)+3/χ^2)
    (1/1000:ℝ)*(1/10)*(1/10)*(2*2-3)/(4*2)=1/800000 ∧
    B 2<73/100000000000 ∧ B 2<1/800000 ∧
    (1/1000:ℝ)*(1/10)*(1/10)*(2*1-3)/(4*1)= -1/400000 ∧
    B 1<18/10000000000 ∧ B 1<1/400000 := by
  have hs : sqrt (1/50:ℝ)<71/500 := by
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/50)
    have hpos := Real.sqrt_nonneg (1/50:ℝ)
    nlinarith only [hsq,hpos]
  have he : Real.exp (1/50000:ℝ)<10001/10000 :=
    (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).trans (by norm_num)
  dsimp only
  norm_num only [one_div,mul_inv_rev,inv_pow] at *
  have hprod := mul_lt_mul_of_pos_right he (by norm_num : (0:ℝ)<71/500)
  have hprod2 := mul_lt_mul_of_pos_left hs (Real.exp_pos (1/50000:ℝ))
  norm_num at hprod hprod2 ⊢
  constructor
  · nlinarith only [hprod,hprod2]
  constructor
  · nlinarith only [hprod,hprod2]
  constructor
  · nlinarith only [hprod,hprod2]
  · nlinarith only [hprod,hprod2]


/-- Exact tail primitives for the leading credit. -/
theorem two_trace_tail_integrals {lam H : ℝ} (hlam : 0<lam) (hH : 0 ≤ H) :
    (∫ t in Ioi H,twoTraceShape lam t*(lam^2*t*exp (-lam*t)))=
      (1/2:ℝ)*(1+lam*H)^2*exp (-2*lam*H) ∧
    (∫ t in Ioi H,twoTraceShape lam t)=(lam*H+2)*exp (-lam*H)/lam := by
  let f := twoTraceShape lam
  let k := fun t ↦ lam^2*t*exp (-lam*t)
  have hs : Ioi H ⊆ Ioi (0:ℝ) := fun t ht ↦ lt_of_le_of_lt hH ht
  have hp : IntegrableOn (fun t ↦ f t*k t) (Ioi (0:ℝ)) := by
    simpa [f,k] using (two_trace_leading_integrals (a := 1) (b := 1) hlam).1.1
  have hi0 : IntegrableOn (fun t : ℝ ↦ exp (-lam*t)) (Ioi 0) := by
    simpa using moment_integrable 0 hlam
  have hi1 : IntegrableOn (fun t : ℝ ↦ t*exp (-lam*t)) (Ioi 0) := by
    simpa using moment_integrable 1 hlam
  have hfi : IntegrableOn f (Ioi (0:ℝ)) := by
    convert hi0.add (hi1.const_mul lam) using 1
    funext t
    dsimp [f,twoTraceShape]
    ring
  have hz : Tendsto (fun t : ℝ ↦ lam*t) atTop atTop :=
    tendsto_id.const_mul_atTop hlam
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hz
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hz
  simp only [Function.comp_def,pow_zero,one_mul,pow_one] at h0 h1
  have hflim : Tendsto f atTop (𝓝 0) := by
    convert h0.add h1 using 1
    · funext t; dsimp [f,twoTraceShape]; simp only [neg_mul]; ring
    · norm_num
  have heq t : (1/2:ℝ)*(1+lam*t)^2*exp (-2*lam*t)=(1/2:ℝ)*(f t)^2 := by
    dsimp [f,twoTraceShape]
    have he : exp (-2*lam*t)=exp (-lam*t)^2 := by
      rw [← exp_nat_mul]
      congr 1
      ring
    rw [he]
    ring
  have hd1 t : HasDerivAt (fun t ↦ -(1/2:ℝ)*(f t)^2) (f t*k t) t := by
    exact (((twoTraceShape_deriv lam t).pow 2).const_mul (-(1/2:ℝ))).congr_deriv
      (by dsimp [f,k]; ring)
  have hd0 t : HasDerivAt
      (fun t : ℝ ↦ -((lam*t+2)*exp (-lam*t)/lam)) (f t) t := by
    have hd := (((((hasDerivAt_id t).const_mul lam).add_const 2).mul
      (((hasDerivAt_id t).const_mul (-lam)).exp)).div_const lam).neg
    convert hd using 1
    · funext s; rfl
    · dsimp [f,twoTraceShape]
      field_simp
      ring
  have ht1 : Tendsto (fun t ↦ -(1/2:ℝ)*(f t)^2) atTop (𝓝 0) := by
    simpa using (hflim.pow 2).const_mul (-(1/2:ℝ))
  have ht0 : Tendsto (fun t : ℝ ↦ -((lam*t+2)*exp (-lam*t)/lam)) atTop (𝓝 0) := by
    have hh := (h1.add (h0.const_mul 2)).div_const lam
    convert hh.neg using 1
    · funext t; simp only [neg_mul]; ring
    · norm_num
  have hpH := hp.mono_set hs
  have hfH := hfi.mono_set hs
  have ht1i := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd1 t) hpH ht1
  have ht0i := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd0 t) hfH ht0
  constructor
  · rw [heq]
    simpa [f,k] using ht1i
  · simpa [f] using ht0i

/-- The printed leading tail, with the absolute value taken only after
both products in the original writer have been integrated. -/
theorem two_trace_leading_tail {a b lam eta tau V H : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0<lam) (heta : 0 ≤ eta)
    (htau : 0<tau) (hV : 0 ≤ V) (hH : 0 ≤ H) :
    |eta*a*b*V*(2*lam*tau-3)/(4*lam*tau)-
      ∫ t in (0:ℝ)..H,twoTraceCredit a b lam eta tau
        (fun _ ↦ WithLp.toLp 2 ![0,V]) t| ≤
    eta*a*b*V*((1/2:ℝ)*(1+lam*H)^2*exp (-2*lam*H)+
      (lam*H+2)*exp (-lam*H)/(lam*tau)) := by
  let f := twoTraceShape lam
  let k := fun t ↦ lam^2*t*exp (-lam*t)
  let credit := twoTraceCredit a b lam eta tau (fun _ ↦ WithLp.toLp 2 ![0,V])
  have hL := two_trace_leading_credit (a := a) (b := b) (eta := eta) (V := V) hlam htau
  have htail := two_trace_tail_integrals hlam hH
  have hs : Ioi H ⊆ Ioi (0:ℝ) := fun t ht ↦ lt_of_le_of_lt hH ht
  have hpk : IntegrableOn (fun t ↦ f t*k t) (Ioi (0:ℝ)) := by
    simpa [f,k] using (two_trace_leading_integrals (a := 1) (b := 1) hlam).1.1
  have hpz : IntegrableOn (fun t ↦ f t*(1-f t)) (Ioi (0:ℝ)) := by
    simpa [f] using (two_trace_leading_integrals (a := 1) (b := 1) hlam).1.2
  have hpkH := hpk.mono_set hs
  have hpzH := hpz.mono_set hs
  have halg t : credit t=eta*a*b*V*(f t*k t-f t*(1-f t)/tau) := by
    dsimp [credit,twoTraceCredit,twoTracePresence,twoTraceVelocity,f,k]
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
    simp
    ring
  have hdiff : eta*a*b*V*(2*lam*tau-3)/(4*lam*tau)-
      (∫ t in (0:ℝ)..H,credit t)=∫ t in Ioi H,credit t := by
    have hh := intervalIntegral.integral_Ioi_sub_Ioi hL.1 hH
    rw [hL.2] at hh
    linarith only [hh]
  rw [hdiff]
  simp_rw [halg]
  rw [integral_const_mul,integral_sub hpkH (hpzH.div_const tau),integral_div]
  have hf0 t (ht : t ∈ Ioi H) : 0 ≤ f t :=
    (twoTraceShape_bounds hlam.le (show 0 ≤ t from le_of_lt (hs ht))).1
  have hf1 t (ht : t ∈ Ioi H) : f t ≤ 1 :=
    (twoTraceShape_bounds hlam.le (show 0 ≤ t from le_of_lt (hs ht))).2
  have hz0 : 0 ≤ ∫ t in Ioi H,f t*(1-f t) :=
    setIntegral_nonneg measurableSet_Ioi (fun t ht ↦ mul_nonneg (hf0 t ht) (by linarith [hf1 t ht]))
  have hfi : IntegrableOn f (Ioi H) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ exp (-lam*t)) (Ioi 0) := by
      simpa using moment_integrable 0 hlam
    have h1 : IntegrableOn (fun t : ℝ ↦ t*exp (-lam*t)) (Ioi 0) := by
      simpa using moment_integrable 1 hlam
    have hi := h0.add (h1.const_mul lam)
    change IntegrableOn (fun t : ℝ ↦ exp (-lam*t)+lam*(t*exp (-lam*t))) (Ioi 0) at hi
    have heq : (fun t : ℝ ↦ exp (-lam*t)+lam*(t*exp (-lam*t)))=f := by
      funext t; dsimp [f,twoTraceShape]; ring
    rw [heq] at hi
    exact hi.mono_set hs
  have hzb : (∫ t in Ioi H,f t*(1-f t)) ≤ ∫ t in Ioi H,f t :=
    setIntegral_mono_on hpzH hfi measurableSet_Ioi (fun t ht ↦ by
      have h0 := hf0 t ht
      nlinarith only [sq_nonneg (f t)])
  have hk0 : 0 ≤ ∫ t in Ioi H,f t*k t :=
    setIntegral_nonneg measurableSet_Ioi (fun t ht ↦
      mul_nonneg (hf0 t ht) (mul_nonneg
        (mul_nonneg (sq_nonneg lam) (hH.trans (le_of_lt ht))) (exp_pos _).le))
  have htri : |(∫ t in Ioi H,f t*k t)-((∫ t in Ioi H,f t*(1-f t))/tau)| ≤
      |∫ t in Ioi H,f t*k t|+|(∫ t in Ioi H,f t*(1-f t))/tau| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
      (∫ t in Ioi H,f t*k t) (-((∫ t in Ioi H,f t*(1-f t))/tau))
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ eta*a*b*V)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_of_nonneg hk0,abs_of_nonneg (div_nonneg hz0 htau.le)] at htri
  have hh := htri.trans (add_le_add_right (div_le_div_of_nonneg_right hzb htau.le) _)
  dsimp [f,k] at hh
  rw [htail.1,htail.2] at hh
  dsimp [f,k]
  rw [htail.1]
  simpa only [div_div] using hh


/-- C3's same all-time analytic remainder bounds every finite precursor
endpoint relative to its leading finite integral. -/
theorem two_trace_finite_remainder {a b lam eta tau V H : ℝ}
    (ha : 0<a) (hlam : 0<lam) (heta : 0 ≤ eta) (htau : 0<tau) (hV : 0 ≤ V)
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) (v0 : v 0=WithLp.toLp 2 ![0,V])
    (equation : ∀ t ∈ Ici (0:ℝ),HasDerivAt v
      ((eta*(inner ℝ (twoTraceVelocity a b lam t) (v t)-
        inner ℝ (twoTracePresence a b lam t) (v t)/tau)) • twoTracePresence a b lam t) t)
    (hH : 0 ≤ H) :
    |v H 0-(∫ t in (0:ℝ)..H,twoTraceCredit a b lam eta tau
      (fun _ ↦ WithLp.toLp 2 ![0,V]) t)| ≤
      eta^2*V*exp (eta*(a^2+b^2))*(a^2+b^2)*a*sqrt (a^2+b^2)*
        (1/2+21/(8*(lam*tau))+3/(lam*tau)^2) := by
  let credit := twoTraceCredit a b lam eta tau v
  let leading := twoTraceCredit a b lam eta tau (fun _ ↦ WithLp.toLp 2 ![0,V])
  let R := fun t ↦ credit t-leading t
  let B := eta^2*V*exp (eta*(a^2+b^2))*(a^2+b^2)*a*sqrt (a^2+b^2)
  have hm := two_trace_error_integral hlam htau
  have hbound := two_trace_remainder_pointwise ha hlam heta htau hV v v0 equation
  have hcont : ContinuousOn credit (Icc 0 H) := by
    intro t ht
    have hv : ContinuousAt v t := (equation t ht.1).continuousAt
    apply ContinuousAt.continuousWithinAt
    dsimp [credit]
    unfold twoTraceCredit
    dsimp [twoTracePresence,twoTraceVelocity,twoTraceShape]
    fun_prop
  have hlead : Continuous leading := by
    dsimp [leading]
    unfold twoTraceCredit
    dsimp [twoTracePresence,twoTraceVelocity,twoTraceShape]
    fun_prop
  have hcredit : IntervalIntegrable credit volume 0 H := by
    rw [← uIcc_of_le hH] at hcont
    exact hcont.intervalIntegrable
  have hleading : IntervalIntegrable leading volume 0 H := hlead.intervalIntegrable 0 H
  have hR : (∫ t in (0:ℝ)..H,R t)=v H 0-(∫ t in (0:ℝ)..H,leading t) := by
    rw [show R=fun t ↦ credit t-leading t from rfl,
      intervalIntegral.integral_sub hcredit hleading,
      ← two_trace_coordinate_integral v v0 equation hH]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hshape t (ht : 0 ≤ t) : 0 ≤ twoTraceErrorShape lam tau t := by
    dsimp [twoTraceErrorShape,twoTraceShape]
    positivity
  have hbi : IntegrableOn (fun t ↦ B*twoTraceErrorShape lam tau t) (Ioi (0:ℝ)) :=
    hm.1.const_mul B
  have hbH : IntervalIntegrable (fun t ↦ B*twoTraceErrorShape lam tau t) volume 0 H := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hH]
    exact hbi.mono_set Ioc_subset_Ioi_self
  have hi := intervalIntegral.norm_integral_le_of_norm_le (f := R) hH (by
    filter_upwards [] with t ht
    simpa only [Real.norm_eq_abs] using hbound t ht.1.le) hbH
  have hj : (∫ t in (0:ℝ)..H,B*twoTraceErrorShape lam tau t) ≤
      ∫ t in Ioi (0:ℝ),B*twoTraceErrorShape lam tau t := by
    rw [intervalIntegral.integral_of_le hH]
    exact setIntegral_mono_set hbi
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg hB (hshape t (le_of_lt ht))) Ioc_subset_Ioi_self.eventuallySubset
  rw [hR,Real.norm_eq_abs] at hi
  exact (hi.trans hj).trans_eq (by rw [integral_const_mul,hm.2])


/-- At twenty trace times the printed leading tail is below 5e-13 V
for both chi=1 and chi=2 (indeed for every chi at least one). -/
theorem two_trace_twenty_tail {χ : ℝ} (hχ : 1 ≤ χ) :
    (1/100000:ℝ)*((1/2:ℝ)*21^2*exp (-40)+22*exp (-20)/χ)<
      5/10000000000000 := by
  have h1 : (163/60:ℝ) ≤ exp 1 := by
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    exact hh
  have h20 : (450000000:ℝ)<exp 20 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 163/60) h1 20
    have he : exp 1^20=exp 20 := by rw [← exp_nat_mul]; norm_num
    rw [he] at hh
    exact (by norm_num : (450000000:ℝ)<(163/60)^20).trans_le hh
  have hn : exp (-20)<(1:ℝ)/450000000 := by
    rw [exp_neg,one_div]
    exact (inv_lt_inv₀ (exp_pos 20) (by norm_num : (0:ℝ)<450000000)).mpr h20
  have hn0 : 0 ≤ exp (-20) := (exp_pos _).le
  have h40 : exp (-40)<((1:ℝ)/450000000)^2 := by
    have he : exp (-40)=exp (-20)^2 := by rw [← exp_nat_mul]; norm_num
    rw [he]
    exact (sq_lt_sq₀ hn0 (by norm_num)).mpr hn
  have hdiv : 22*exp (-20)/χ ≤ 22*exp (-20) :=
    div_le_self (by positivity) hχ
  nlinarith only [hn,h40,hdiv]

/-- Generic finite sign controls: the exact C3 remainder and the leading
finite tail are subtracted before any native error is admitted. -/
theorem two_trace_finite_signs {a b lam eta tau V H : ℝ}
    (ha : 0<a) (hb : 0 ≤ b) (hlam : 0<lam) (heta : 0 ≤ eta)
    (htau : 0<tau) (hV : 0 ≤ V)
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) (v0 : v 0=WithLp.toLp 2 ![0,V])
    (equation : ∀ t ∈ Ici (0:ℝ),HasDerivAt v
      ((eta*(inner ℝ (twoTraceVelocity a b lam t) (v t)-
        inner ℝ (twoTracePresence a b lam t) (v t)/tau)) • twoTracePresence a b lam t) t)
    (hH : 0 ≤ H) :
    let leading := eta*a*b*V*(2*lam*tau-3)/(4*lam*tau)
    let B := eta^2*V*exp (eta*(a^2+b^2))*(a^2+b^2)*a*sqrt (a^2+b^2)*
      (1/2+21/(8*(lam*tau))+3/(lam*tau)^2)
    let tail := eta*a*b*V*((1/2:ℝ)*(1+lam*H)^2*exp (-2*lam*H)+
      (lam*H+2)*exp (-lam*H)/(lam*tau))
    |v H 0-leading| ≤ B+tail ∧
      (B+tail<leading → 0<v H 0) ∧ (leading< -(B+tail) → v H 0<0) := by
  intro leading B tail
  have hr := two_trace_finite_remainder ha hlam heta htau hV v v0 equation hH
  have ht := two_trace_leading_tail ha.le hb hlam heta htau hV hH
  let L := ∫ t in (0:ℝ)..H,twoTraceCredit a b lam eta tau
    (fun _ ↦ WithLp.toLp 2 ![0,V]) t
  have hh : |v H 0-leading| ≤ B+tail := by
    calc
      _ = |(v H 0-L)+(L-leading)| := by congr 1; ring
      _ ≤ |v H 0-L|+|L-leading| := abs_add_le _ _
      _ ≤ B+tail := add_le_add hr (by simpa only [abs_sub_comm] using ht)
  have hbnd := abs_le.mp hh
  exact ⟨hh,fun hm ↦ by linarith only [hbnd.1,hm],fun hm ↦ by linarith only [hbnd.2,hm]⟩


/-- Both printed controls have strict finite margins even after the
analytic remainder and twenty-trace-time tail; their limits have the same
opposite signs. No limit assertion is made about a noisy native path. -/
theorem two_trace_numeric_signs {lam tau V : ℝ} (hlam : 0<lam) (htau : 0<tau)
    (hV : 0<V) (choice : lam*tau=1 ∨ lam*tau=2)
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) (v0 : v 0=WithLp.toLp 2 ![0,V])
    (equation : ∀ t ∈ Ici (0:ℝ),HasDerivAt v
      (((1/1000:ℝ)*(inner ℝ (twoTraceVelocity (1/10) (1/10) lam t) (v t)-
        inner ℝ (twoTracePresence (1/10) (1/10) lam t) (v t)/tau)) •
          twoTracePresence (1/10) (1/10) lam t) t) :
    ∃ limit : ℝ,Tendsto (fun t ↦ v t 0) atTop (𝓝 limit) ∧
      (lam*tau=2 → 0<limit ∧ V/10000000<v (20/lam) 0) ∧
      (lam*tau=1 → limit<0 ∧ v (20/lam) 0< -V/10000000) := by
  let B := fun χ : ℝ ↦ (1/1000)^2*exp ((1/1000)*((1/10)^2+(1/10)^2))*
    ((1/10)^2+(1/10)^2)*(1/10)*sqrt ((1/10)^2+(1/10)^2)*
      (1/2+21/(8*χ)+3/χ^2)
  let lead := (1/1000:ℝ)*(1/10)*(1/10)*V*(2*lam*tau-3)/(4*lam*tau)
  obtain ⟨r,hr,hrb⟩ := two_trace_full_remainder (by norm_num : (0:ℝ)<1/10)
    hlam (by norm_num : (0:ℝ) ≤ 1/1000) htau hV.le v v0 equation
  have hfinite := (two_trace_finite_signs (by norm_num : (0:ℝ)<1/10)
    (by norm_num : (0:ℝ) ≤ 1/10) hlam (by norm_num : (0:ℝ) ≤ 1/1000)
    htau hV.le v v0 equation (by positivity : (0:ℝ) ≤ 20/lam)).1
  have hχ : 1 ≤ lam*tau := by
    rcases choice with hc | hc <;> linarith only [hc]
  have htime : lam*(20/lam)=20 := by field_simp
  have htime2 : -2*lam*(20/lam)= -40 := by field_simp; ring
  have htail0 := mul_lt_mul_of_pos_left (two_trace_twenty_tail hχ) hV
  have htail : (1/1000:ℝ)*(1/10)*(1/10)*V*
      ((1/2:ℝ)*(1+lam*(20/lam))^2*exp (-2*lam*(20/lam))+
        (lam*(20/lam)+2)*exp (-lam*(20/lam))/(lam*tau))<
          (5/10000000000000:ℝ)*V := by
    rw [htime,htime2,show -lam*(20/lam)= -20 by nlinarith only [htime]]
    convert htail0 using 1
    all_goals ring
  have hb : |r| ≤ V*B (lam*tau) := by
    convert hrb using 1
    all_goals dsimp [B]; ring
  have hf : |v (20/lam) 0-lead|<V*B (lam*tau)+(5/10000000000000:ℝ)*V := by
    apply lt_of_le_of_lt hfinite
    have heq : (1/1000:ℝ)^2*V*exp ((1/1000)*((1/10)^2+(1/10)^2))*
        ((1/10)^2+(1/10)^2)*(1/10)*sqrt ((1/10)^2+(1/10)^2)*
          (1/2+21/(8*(lam*tau))+3/(lam*tau)^2)=V*B (lam*tau) := by dsimp [B]; ring
    rw [heq]
    exact add_lt_add_right htail _
  have controls := two_trace_numeric_controls
  change _ ∧ B 2<_ ∧ B 2<_ ∧ _ ∧ B 1<_ ∧ B 1<_ at controls
  refine ⟨lead+r,hr,?_,?_⟩
  · intro hc
    have hl : lead=V/800000 := by dsimp [lead]; rw [show 2*lam*tau=2*(lam*tau) by ring,
      show 4*lam*tau=4*(lam*tau) by ring,hc]; ring
    rw [hc] at hb hf
    rw [hl] at hf ⊢
    have hB := mul_lt_mul_of_pos_left controls.2.1 hV
    have hbr := abs_le.mp hb
    have hfr := abs_lt.mp hf
    constructor <;> nlinarith only [hbr.1,hfr.1,hB,hV]
  · intro hc
    have hl : lead= -V/400000 := by dsimp [lead]; rw [show 2*lam*tau=2*(lam*tau) by ring,
      show 4*lam*tau=4*(lam*tau) by ring,hc]; ring
    rw [hc] at hb hf
    rw [hl] at hf ⊢
    have hB := mul_lt_mul_of_pos_left controls.2.2.2.2.1 hV
    have hbr := abs_le.mp hb
    have hfr := abs_lt.mp hf
    constructor <;> nlinarith only [hbr.2,hfr.2,hB,hV]


end
end MindFormal

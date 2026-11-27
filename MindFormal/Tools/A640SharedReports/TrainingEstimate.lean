import MindFormal.Tools.A640SharedReports.FastFilter
import MindFormal.Tools.A640SharedReports.TrainingRow
import MindFormal.Tools.Corridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory

def trainingLink (t:ℝ):ℝ:=teachingLimit*(1-Real.exp (-(teachingGain*(13/200))*t))

theorem trainingLink_initial:trainingLink 0=0:=by simp [trainingLink]

theorem trainingLink_bounds {t:ℝ} (ht:t∈Icc 0 1):
    0≤trainingLink t ∧ trainingLink t≤1/100000:=by
  have hm:=teachingGain_positive
  have hw:0<teachingLimit:=lt_trans (by norm_num) teachingLimit_bounds.1
  have he:=Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -(teachingGain*(13/200))*t≤0)
  have het:=Real.exp_le_exp.mpr (by nlinarith [ht.2] : -(teachingGain*(13/200))≤
      -(teachingGain*(13/200))*t)
  have hend:=teachingGain_endpoint
  rw [show -teachingGain*(13/200)=-(teachingGain*(13/200)) by ring] at hend
  unfold trainingLink
  constructor
  · positivity
  · nlinarith

theorem trainingLink_deriv (t:ℝ):HasDerivAt trainingLink
    (teachingGain*((13/200)*(teachingLimit-trainingLink t))) t:=by
  unfold trainingLink
  have hd:=((((hasDerivAt_id t).const_mul (-(teachingGain*(13/200)))).exp).const_sub 1).const_mul teachingLimit
  convert hd using 1 <;> simp only [id_eq]
  ring

theorem trainingLink_integral (t:ℝ):trainingLink t=
    teachingGain*(∫ s in 0..t,(13/200)*(teachingLimit-trainingLink s)):=by
  rw [← intervalIntegral.integral_const_mul]
  have hc:Continuous (fun s ↦ teachingGain*((13/200)*(teachingLimit-trainingLink s))):=by
    unfold trainingLink;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ trainingLink_deriv s)
    (hc.intervalIntegrable _ _),trainingLink_initial,sub_zero]

/-- The ramp errors are integrated before Gronwall. In particular the
initial activity and trace lag is not charged for the whole training unit. -/
theorem training_integral_error {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T:ℝ} (hT:T∈Icc 0 1) (e f:ℝ→E)
    (he:Continuous e) (hf:Continuous f)
    (eqn:∀ t∈Icc 0 T,e t=teachingGain • ∫ s in 0..t,f s)
    (bound:∀ t∈Icc 0 T,‖f t‖≤
      (601/10000)*((1/10)*Real.exp (-1000000*t)+288/10000000)+
      (263/2000)*((1/10)*(1+1000000*t)*Real.exp (-1000000*t)+288/10000000)+
      (51/625)*‖e t‖):
    ∀ t∈Icc 0 T,‖e t‖≤46/10000000000:=by
  let dx:ℝ→ℝ:=fun t ↦ (1/10)*Real.exp (-1000000*t)+288/10000000
  let dr:ℝ→ℝ:=fun t ↦ (1/10)*(1+1000000*t)*Real.exp (-1000000*t)+288/10000000
  have hc:Continuous (fun s ↦ (601/10000)*dx s+(263/2000)*dr s+(51/625)*‖e s‖):=by
    dsimp [dx,dr];fun_prop
  have hpre:∀ t∈Icc 0 T,‖e t‖≤(4574/1000000000000)+
      (teachingGain*(51/625))*(∫ s in 0..t,‖e s‖):=by
    intro t ht
    have hramps:=fast_ramp_integrals (ν:=1000000) (a:=1/10) (d:=288/10000000)
      (by norm_num) (by norm_num) ht.1
    have hdx:(∫ s in 0..t,dx s)≤289/10000000:=by
      dsimp [dx]
      nlinarith [hramps.1,ht.2.trans hT.2]
    have hdr:(∫ s in 0..t,dr s)≤29/1000000:=by
      dsimp [dr]
      nlinarith [hramps.2,ht.2.trans hT.2]
    have hi:‖∫ s in 0..t,f s‖≤
        (601/10000)*(∫ s in 0..t,dx s)+(263/2000)*(∫ s in 0..t,dr s)+
        (51/625)*(∫ s in 0..t,‖e s‖):=by
      apply (intervalIntegral.norm_integral_le_integral_norm (μ:=volume) ht.1).trans
      calc
        _ ≤ ∫ s in 0..t,(601/10000)*dx s+(263/2000)*dr s+(51/625)*‖e s‖:=
          intervalIntegral.integral_mono_on ht.1 (hf.norm.intervalIntegrable _ _)
            (hc.intervalIntegrable _ _) (fun s hs ↦ bound s ⟨hs.1,hs.2.trans ht.2⟩)
        _ = (601/10000)*(∫ s in 0..t,dx s)+(263/2000)*(∫ s in 0..t,dr s)+
            (51/625)*(∫ s in 0..t,‖e s‖):=by
          have hxc:Continuous dx:=by dsimp [dx];fun_prop
          have hrc:Continuous dr:=by dsimp [dr];fun_prop
          have h1:IntervalIntegrable (fun s ↦ (601/10000)*dx s) volume 0 t:=
            (hxc.const_mul _).intervalIntegrable _ _
          have h2:IntervalIntegrable (fun s ↦ (263/2000)*dr s) volume 0 t:=
            (hrc.const_mul _).intervalIntegrable _ _
          have h3:IntervalIntegrable (fun s ↦ (51/625)*‖e s‖) volume 0 t:=
            (he.norm.const_mul _).intervalIntegrable _ _
          rw [intervalIntegral.integral_add (h1.add h2) h3,
            intervalIntegral.integral_add h1 h2]
          simp only [intervalIntegral.integral_const_mul]
    rw [eqn t ht,norm_smul,Real.norm_eq_abs,abs_of_pos teachingGain_positive]
    have hp:teachingGain*((601/10000)*(∫ s in 0..t,dx s)+
        (263/2000)*(∫ s in 0..t,dr s))≤4574/1000000000000:=by
      have ha:teachingGain*((601/10000)*(∫ s in 0..t,dx s)+
          (263/2000)*(∫ s in 0..t,dr s))≤teachingGain*
            ((601/10000)*(289/10000000)+(263/2000)*(29/1000000)):=by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hdx (by norm_num))
          (mul_le_mul_of_nonneg_left hdr (by norm_num))) teachingGain_positive.le
      exact ha.trans (by nlinarith [teachingGain_upper])
    nlinarith [mul_le_mul_of_nonneg_left hi teachingGain_positive.le]
  have hg:=pathwise_integral_gronwall (by norm_num : (0:ℝ)≤4574/1000000000000)
    (mul_nonneg teachingGain_positive.le (by norm_num : (0:ℝ)≤51/625))
    (fun t ↦ ‖e t‖) he.norm (fun _ _ ↦ norm_nonneg _) hpre
  intro t ht
  have hexp:Real.exp ((teachingGain*(51/625))*t)≤10001/10000:=by
    have hb:(teachingGain*(51/625))*t≤(824/1000000)*(51/625):=by
      nlinarith [ht.2.trans hT.2,teachingGain_upper,teachingGain_positive]
    apply (Real.exp_le_exp.mpr hb).trans
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hh:=hg t ht
  nlinarith

end
end MindFormal.A640SharedReports

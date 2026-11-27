import MindFormal.Chapters.Ch07.SpacingReadCurve
import MindFormal.Chapters.Ch07.NeutralComparison
import MindFormal.Run.ReferenceConvolution
import MindFormal.Chapters.Ch04.LearningWindows
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Finite comparison of SP9 with the complete reference and the original
own-noise answer records. The primitive enclosures are on the entering state,
complete target and read function; endpoint error and native acts are derived. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
namespace SpacingTransfer

/-- I's evaluated cue-evoked response, retaining the entering activity. -/
theorem convolution (x K t0 t : ℝ) :
    Real.exp (-t)*x+(∫ s in t0..t0+t,
      Real.exp (-(t0+t-s))*(K*(1-Real.exp (-(s-t0)))/4))=
      x*Real.exp (-t)+SpacingReadCurve.response t*K := by
  have he (s : ℝ) : Real.exp (-(t0+t-s))*Real.exp (-(s-t0))=Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hd (s : ℝ) : HasDerivAt
      (fun s ↦ K/4*(Real.exp (-(t0+t-s))-s*Real.exp (-t)))
      (Real.exp (-(t0+t-s))*(K*(1-Real.exp (-(s-t0)))/4)) s := by
    convert ((((hasDerivAt_id s).const_sub (t0+t)).neg.exp).sub
      ((hasDerivAt_id s).mul_const (Real.exp (-t)))).const_mul (K/4) using 1
    · rfl
    · dsimp only [id_eq]
      rw [mul_sub]
      have := he s
      linear_combination -(K/4)*this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [SpacingReadCurve.response,show -(t0+t-(t0+t))=(0:ℝ) by ring,
    Real.exp_zero,show -(t0+t-t0)= -t by ring]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- A finite certificate's entering-state and COMPLETE target enclosures
imply the shape allowance on the solved read, with the full reference intact. -/
theorem reference_error (C : LearningRun Ω N n T Λ J noise) (z : Ω) (i : Fin N)
    {t0 t x K e0 eT : ℝ} (ht0 : 0 ≤ t0) (ht : 0 ≤ t) (hH : t0+t ≤ C.horizon)
    (hnu : C.data.toPhysicalNoiseData.data.activity.ν=1) (heT : 0 ≤ eT)
    (entering : |C.refAct z i t0-x| ≤ e0)
    (forcing : ∀ s ∈ Ioc t0 (t0+t),
      |(C.reference z).target i s-K*(1-Real.exp (-(s-t0)))/4| ≤ eT) :
    |C.refAct z i (t0+t)-
      (x*Real.exp (-t)+SpacingReadCurve.response t*K)| ≤ e0+eT := by
  have horder : t0 ≤ t0+t := by linarith
  have hformula := learningReference_activity_shift (C.reference z) i ht0 horder hH
  change C.refAct z i (t0+t)=_ at hformula
  rw [hnu,show t0+t-t0=t by ring] at hformula
  simp only [neg_mul,one_mul] at hformula
  change C.refAct z i (t0+t)=Real.exp (-t)*C.refAct z i t0+
    (∫ s in t0..t0+t, Real.exp (-(t0+t-s))*(C.reference z).target i s) at hformula
  have htarget := learningReference_target_integrable (C.reference z) i
  have hi : IntervalIntegrable ((C.reference z).target i) volume t0 (t0+t) :=
    htarget.mono_set (by
      rw [uIcc_of_le horder,uIcc_of_le C.horizon.coe_nonneg]
      exact Icc_subset_Icc ht0 hH)
  have hi1 := hi.continuousOn_mul
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp (-(t0+t-s))) (uIcc t0 (t0+t)))
  have hi2 : IntervalIntegrable (fun s : ℝ ↦
      Real.exp (-(t0+t-s))*(K*(1-Real.exp (-(s-t0)))/4)) volume t0 (t0+t) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) horder
    (Filter.Eventually.of_forall fun s hs ↦ show
      ‖Real.exp (-(t0+t-s))*((C.reference z).target i s-
        K*(1-Real.exp (-(s-t0)))/4)‖ ≤ Real.exp (-(t0+t-s))*eT from by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (forcing s hs) (Real.exp_pos _).le)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hdiff : (∫ s in t0..t0+t, Real.exp (-(t0+t-s))*
      ((C.reference z).target i s-K*(1-Real.exp (-(s-t0)))/4))=
      (∫ s in t0..t0+t, Real.exp (-(t0+t-s))*(C.reference z).target i s)-
        ∫ s in t0..t0+t, Real.exp (-(t0+t-s))*(K*(1-Real.exp (-(s-t0)))/4) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [Real.norm_eq_abs,hdiff,intervalIntegral.integral_mul_const] at hint
  have hk := exp_decay_integral 1 t0 (t0+t)
  simp only [one_mul,neg_mul,show t0+t-t0=t by ring] at hk
  rw [hk] at hint
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hinitial : |Real.exp (-t)*(C.refAct z i t0-x)| ≤ e0 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-t)*e0 := mul_le_mul_of_nonneg_left entering (Real.exp_pos _).le
      _ ≤ e0 := mul_le_of_le_one_left ((abs_nonneg _).trans entering) he
  have hm : (1-Real.exp (-t))*eT ≤ eT := by nlinarith [Real.exp_pos (-t)]
  rw [← convolution x K t0 t,hformula]
  convert (abs_add_le
    (Real.exp (-t)*(C.refAct z i t0-x))
    ((∫ s in t0..t0+t, Real.exp (-(t0+t-s))*(C.reference z).target i s)-
      ∫ s in t0..t0+t, Real.exp (-(t0+t-s))*(K*(1-Real.exp (-(s-t0)))/4))).trans
        (add_le_add hinitial (hint.trans hm)) using 1
  congr 1
  ring

/-- The same certificate on every draw gives the full noisy score error.
The read enclosure is tested at every physical state in the original tube,
so all value effects and native returned inputs remain charged. -/
theorem own_score (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hu : C.control.εu=0) (i : Fin N) {t0 probe m p ell delta K e0 eT eO : ℝ}
    (ht0 : 0 ≤ t0) (hH : t0+probe ≤ C.horizon)
    (hnu : C.run.data.toPhysicalNoiseData.data.activity.ν=1) (heT : 0 ≤ eT)
    (entering : ∀ z, |C.run.refAct z i t0-
      m*SpacingReadCurve.xp p*Real.exp (-delta)*(1+Real.exp (-p-ell))| ≤ e0)
    (forcing : ∀ z, ∀ s ∈ Ioc t0 (t0+probe),
      |(C.reference z).target i s-m*K*(1-Real.exp (-(s-t0)))/4| ≤ eT)
    (read_bound : ∀ z ∈ C.run.good, ∀ s ∈ Icc t0 (t0+probe),
      ∀ y : PhysicalState N n T Λ, ‖y.val-C.run.refState z s‖ ≤ C.run.control.error →
      |C.run.data.reads.output (physicalReadState i y)-mindActivity y.val i| ≤ eO) :
    MeasurableSet C.run.good ∧
    1-C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 probe,
      |learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z i (t0+t)-
        m*SpacingReadCurve.read p t delta K ell| ≤
      e0+eT+C.run.control.error+eO := by
  obtain ⟨hm,hprob,ho,hstate⟩ := C.own_tube hC hu
  refine ⟨hm,hprob,ho,fun z hz t ht ↦ ?_⟩
  rcases ht with ⟨htl,htu⟩
  have htime : t0+t ∈ Icc 0 (C.horizon : ℝ) := ⟨by linarith,by linarith⟩
  have hx := reference_error C.run z i ht0 htl htime.2 hnu heT (entering z)
    (fun s hs ↦ forcing z s ⟨hs.1,by linarith [hs.2]⟩)
  have hcoord := (hstate z hz (t0+t) htime).2 (.inr (.inl i))
  have hr := read_bound z hz (t0+t) ⟨by linarith,by linarith⟩
    ((C.run.data.toPhysicalNoiseData.globalData z).realPath (t0+t))
    (hstate z hz (t0+t) htime).1
  have hmodel : (m*SpacingReadCurve.xp p*Real.exp (-delta)*(1+Real.exp (-p-ell)))*
      Real.exp (-t)+SpacingReadCurve.response t*(m*K)=m*SpacingReadCurve.read p t delta K ell := by
    unfold SpacingReadCurve.response SpacingReadCurve.read
    ring
  rw [hmodel] at hx
  have h := (abs_sub_le
    (learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z i (t0+t))
    (C.run.coordinate z (.inr (.inl i)) (t0+t))
    (m*SpacingReadCurve.read p t delta K ell)).trans
      (add_le_add hr ((abs_sub_le _ (C.run.refAct z i (t0+t)) _).trans (add_le_add hcoord hx)))
  linarith

/-- Primitive finite enclosures and a strict computed answer margin derive
the next original V record. The sole-output and release tests are the read
conditions; neither a native answer nor its probability is supplied. -/
theorem native_window (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hu : C.control.εu=0) (i : Fin N) (slot : ℕ)
    {t0 probe wait m p ell delta K e0 eT eO : ℝ}
    (ht0 : 0 ≤ t0) (hw : 0 ≤ wait) (hwp : wait ≤ probe)
    (hH : t0+probe ≤ C.horizon)
    (hnu : C.run.data.toPhysicalNoiseData.data.activity.ν=1) (heT : 0 ≤ eT)
    (entering : ∀ z, |C.run.refAct z i t0-
      m*SpacingReadCurve.xp p*Real.exp (-delta)*(1+Real.exp (-p-ell))| ≤ e0)
    (forcing : ∀ z, ∀ s ∈ Ioc t0 (t0+probe),
      |(C.reference z).target i s-m*K*(1-Real.exp (-(s-t0)))/4| ≤ eT)
    (read_bound : ∀ y : PhysicalState N n T Λ,
      |C.run.data.reads.output (physicalReadState i y)-mindActivity y.val i| ≤ eO)
    (only : ∀ j, C.run.data.reads.outputs j=true ↔ j=i)
    (release : ∀ z ∈ C.run.good, t0 ≤ (C.run.schedule z).release slot ∧
      (C.run.schedule z).release slot ≤ t0+probe)
    (before : ∀ t ∈ Ico 0 wait,
      m*SpacingReadCurve.read p t delta K ell+(e0+eT+eO) <
        C.run.data.reads.actionBar-C.run.error)
    (winner : C.run.data.reads.actionBar+C.run.error+(e0+eT+eO) ≤
      m*SpacingReadCurve.read p probe delta K ell) :
    MeasurableSet C.run.good ∧
    1-C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    (∀ z ∈ C.run.good, ∀ t ∈ Icc 0 probe,
      |learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z i (t0+t)-
        m*SpacingReadCurve.read p t delta K ell| ≤ e0+eT+C.run.control.error+eO) ∧
    C.run.good ⊆ C.run.act slot i (t0+wait) (t0+probe) ∧
    1-C.run.control.failure ≤ C.run.data.μ.real (C.run.act slot i (t0+wait) (t0+probe)) := by
  have hp := hw.trans hwp
  obtain ⟨hm,hprob,ho,hscore⟩ := own_score C hC hu i ht0 hH hnu heT entering forcing
    (fun _ _ _ _ y _ ↦ read_bound y)
  have model (z : Ω) (t : ℝ) (ht : t ∈ Icc 0 probe) :
      |C.run.score z i (t0+t)-m*SpacingReadCurve.read p t delta K ell| ≤ e0+eT+eO := by
    rcases ht with ⟨htl,htu⟩
    have hHR : t0+probe ≤ (C.run.horizon : ℝ) := hH
    have hx := reference_error C.run z i ht0 htl
      (show t0+t ≤ (C.run.horizon : ℝ) from by linarith)
      hnu heT (entering z) (fun s hs ↦ forcing z s ⟨hs.1,by linarith [hs.2]⟩)
    have hr := read_bound ((C.reference z).realPath (t0+t))
    have hmodel : (m*SpacingReadCurve.xp p*Real.exp (-delta)*(1+Real.exp (-p-ell)))*
        Real.exp (-t)+SpacingReadCurve.response t*(m*K)=m*SpacingReadCurve.read p t delta K ell := by
      unfold SpacingReadCurve.response SpacingReadCurve.read
      ring
    rw [hmodel] at hx
    exact (abs_sub_le _ (C.run.refAct z i (t0+t)) _).trans (add_le_add hr hx) |>.trans_eq (by ring)
  let W : ∀ z ∈ C.run.good, LearningWindowMargins C.run z i (t0+wait) (t0+probe) :=
    fun z _ ↦ {
      phase := t0
      phase_nonneg := ht0
      phase_lower := by linarith
      lower_nonneg := by linarith
      ordered := by linarith
      within := hH
      output := (only i).mpr rfl
      winner := by
        have hx := (abs_le.mp (model z probe ⟨hp,le_rfl⟩)).1
        linarith
      before := by
        intro j hj t ht
        have hji := (only j).mp hj
        subst j
        have ht' : t-t0 ∈ Icc 0 probe := ⟨by linarith [ht.1],by linarith [ht.2]⟩
        have hx := (abs_le.mp (model z (t-t0) ht')).2
        rw [add_sub_cancel] at hx
        have hb := before (t-t0) ⟨by linarith [ht.1],by linarith [ht.2]⟩
        linarith
      rivals := by
        intro j hji hj
        exact False.elim (hji ((only j).mp hj)) }
  exact ⟨hm,hprob,ho,hscore,learningRun_window_on_good C.run slot i W release,
    learningRun_window_probability C.run slot i W release⟩

end SpacingTransfer
end
end MindFormal

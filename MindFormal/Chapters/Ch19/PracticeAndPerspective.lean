import MindFormal.Tools.DampedVector
import MindFormal.Run.ProjectedHistory
import MindFormal.Run.OwnLinearNoise
import MindFormal.Chapters.Ch19.SilentTwin
import MindFormal.Chapters.Ch19.SilentExample
import MindFormal.Chapters.Ch19.ProjectedGroupProbe
import MindFormal.Chapters.Ch19.ProjectedGroup
import MindFormal.Chapters.Ch19.ProbeResidence
import MindFormal.Chapters.Ch19.ProbeLearning
import MindFormal.Chapters.Ch19.ProbeComparison
import MindFormal.Chapters.Ch19.ProbeCertificate
import MindFormal.Chapters.Ch19.Probe
import MindFormal.Chapters.Ch19.MeaningTimes
import MindFormal.Chapters.Ch19.MeaningProbability
import MindFormal.Chapters.Ch19.MeaningMeasurements
import MindFormal.Chapters.Ch19.MeaningGroup
import MindFormal.Chapters.Ch19.MeaningCertificate
import MindFormal.Chapters.Ch19.Meaning
import MindFormal.Tools.AwareSets
import MindFormal.Chapters.Ch19.GroupAware
import MindFormal.Chapters.Ch19.Directions
import MindFormal.Chapters.Ch19.Aware
import MindFormal.Chapters.Ch18.SameObject
import MindFormal.Chapters.Ch18.NoiseBudget
import MindFormal.Chapters.Ch15.Directions
import MindFormal.Chapters.Ch12.Writers
import MindFormal.Chapters.Ch12.Stationary
import MindFormal.Chapters.Ch12.Contrasts
import MindFormal.Chapters.Ch07.CoupledRecall
import MindTag
import MindFormal.Run.NativeWriterKernel
import MindFormal.Run.FullReferenceEvent
import MindFormal.Run.SupportRecords
import MindFormal.Run.ReferenceConvolution
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- 23.16, CD20.1.1 and CD20.1.5; L39. P: E is any admitted experiment on its
own state dependent noise; omega, i, b, ell and t choose its path, complete row
projection, reference phase targets and horizon. E: ht is the time domain,
h_ell the integrable reference forcing and h_noise the stated cumulative own
innovation budget. The exact signed remainder is the complete native forcing
minus the nominated binding forcing, so both writers and all native changes
remain. The reference is evaluated on the same realized receiver-dose clock.
The bound uses its actual time dependent kernel and exactly twice the noise
budget; a ceiling follows from the complete finite margin h_margin. -/
theorem separatingPractice_own_maintenance
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (b : Fin N → ℝ) (ell : ℝ → ℝ) {t noise ceiling : ℝ} (ht : 0 ≤ t)
    (h_ell : IntervalIntegrable (fun s ↦ ProjectedHistory.loss (E.supportHistory ω) i s * ell s)
      volume 0 t)
    (h_noise : ∀ s ∈ Icc 0 t, |ProjectedHistory.noise (E.supportHistory ω) i b s| ≤ noise) :
    let G := E.supportHistory ω
    let loss := ProjectedHistory.loss G i
    let forcing := ProjectedHistory.forcing G i b
    let remainder := fun s ↦ forcing s-loss s*ell s
    let reference := doseRetention loss t*ProjectedHistory.row G i b 0+
      ∫ s in (0 : ℝ)..t, doseKernel loss t s*loss s*ell s
    |ProjectedHistory.row G i b t-reference| ≤ forcingBill loss remainder t+2*noise ∧
    (reference+forcingBill loss remainder t+2*noise < ceiling →
      ProjectedHistory.row G i b t < ceiling) := by
  dsimp only
  let G := E.supportHistory ω
  let μ := ProjectedHistory.loss G i
  let F := ProjectedHistory.forcing G i b
  let ξ := ProjectedHistory.noise G i b
  have hμ := ProjectedHistory.loss_integrable G i ht
  have hF := ProjectedHistory.forcing_integrable G i b ht
  have hiell := h_ell.continuousOn_mul (doseKernel_continuousOn hμ)
  have hn := damped_noise_bound ht hμ (fun s _ ↦ ProjectedHistory.own_loss_nonneg E ω i s)
    (ProjectedHistory.noise_continuous G i b).continuousOn
    (by simpa only [Real.norm_eq_abs] using h_noise)
  have hn0 : 0 ≤ noise := (abs_nonneg (ξ 0)).trans (h_noise 0 ⟨le_rfl,ht⟩)
  have hn' : |ξ t-∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ξ s| ≤ 2*noise := by
    change |ξ t-∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ξ s| ≤ _ at hn
    exact hn.trans (by nlinarith [(show 0 < doseRetention μ t from Real.exp_pos _)])
  have hid : ProjectedHistory.row G i b t-
      (doseRetention μ t*ProjectedHistory.row G i b 0+
        ∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ell s) =
      (∫ s in (0 : ℝ)..t, doseKernel μ t s*(F s-μ s*ell s))+
        (ξ t-∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ξ s) := by
    have hsplit : (∫ s in (0 : ℝ)..t, doseKernel μ t s*(F s-μ s*ell s)) =
        (∫ s in (0 : ℝ)..t, doseKernel μ t s*F s)-
          ∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ell s := by
      simpa only [mul_sub,mul_assoc] using intervalIntegral.integral_sub
        (hF.continuousOn_mul (doseKernel_continuousOn hμ)) hiell
    rw [ProjectedHistory.exposure_history_kernel G i b ht,hsplit]
    change (doseRetention μ t*ProjectedHistory.row G i b 0+
      (∫ s in (0 : ℝ)..t, doseKernel μ t s*F s))+
      (ξ t-∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ξ s)-
      (doseRetention μ t*ProjectedHistory.row G i b 0+
        ∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ell s) = _
    ring
  have hforce : |∫ s in (0 : ℝ)..t, doseKernel μ t s*(F s-μ s*ell s)| ≤
      forcingBill μ (fun s ↦ F s-μ s*ell s) t := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, ‖doseKernel μ t s*(F s-μ s*ell s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      _ = _ := by
        unfold forcingBill
        apply intervalIntegral.integral_congr
        intro s _
        simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (doseKernel_pos μ t s)]
  have hb : |ProjectedHistory.row G i b t-
      (doseRetention μ t*ProjectedHistory.row G i b 0+
        ∫ s in (0 : ℝ)..t, doseKernel μ t s*μ s*ell s)| ≤
      forcingBill μ (fun s ↦ F s-μ s*ell s) t+2*noise := by
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hforce hn')
  refine ⟨hb,fun hm ↦ ?_⟩
  have hu := (abs_le.mp hb).2
  linarith

/-- 23.16, L39. P: H and z ask about a finite physical horizon and retained
fraction; a is a positive matched gain/activity factor. E: hH, hz0, hz1 and
ha are exactly the finite horizon and nontrivial fraction domain. There are
arbitrarily small positive binding fractions whose homogeneous retained
component is still strictly greater than z. Prediction forcing and native
innovations are separate terms and are not removed from the native writer.
The same statement applies when a is gain times the binding fraction and the
small variable is receiving activity. No uniform finite-time loss follows. -/
theorem separatingPractice_no_uniform_physical_time
    (H z a : ℝ) (hH : 0 ≤ H) (hz0 : 0 < z) (hz1 : z < 1) (ha : 0 < a) :
    ∀ radius : ℝ, 0 < radius → ∃ small : ℝ, 0 < small ∧ small < radius ∧
      small < 1 ∧ z < Real.exp (-small*a*H) := by
  intro radius hr
  let small := min (min radius 1) ((-Real.log z)/(a*H+1))/2
  have hl : 0 < -Real.log z := neg_pos.mpr (Real.log_neg hz0 hz1)
  have hd : 0 < a*H+1 := by positivity
  have hs : 0 < small := by dsimp [small]; positivity
  have hs0 : small < min radius 1 := by
    have hm := min_le_left (min radius 1) ((-Real.log z)/(a*H+1))
    dsimp only [small]
    linarith [lt_min hr (show (0 : ℝ) < 1 by norm_num)]
  have hsq : small < (-Real.log z)/(a*H+1) := by
    have hm := min_le_right (min radius 1) ((-Real.log z)/(a*H+1))
    dsimp only [small]
    linarith [div_pos hl hd]
  refine ⟨small,hs,hs0.trans_le (min_le_left _ _),hs0.trans_le (min_le_right _ _),?_⟩
  rw [← Real.exp_log hz0,Real.exp_lt_exp]
  have hm := (lt_div_iff₀ hd).mp hsq
  nlinarith


def bindingCycle (D F : ℝ) (z : ℝ) : ℝ :=
  Real.exp (-F)*(1-(1-z)*Real.exp (-D))

def bindingSeparationLimit (D F : ℝ) : ℝ :=
  Real.exp (-F)*(1-Real.exp (-D))/(1-Real.exp (-(D+F)))

def bindingJointLimit (D F : ℝ) : ℝ :=
  (1-Real.exp (-D))/(1-Real.exp (-(D+F)))

theorem binding_cycle_multiplier {D F : ℝ} (hD : 0 < D) (hF : 0 < F) :
    0 < Real.exp (-(D+F)) ∧ Real.exp (-(D+F)) < 1 := by
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith)⟩

/-- 23.16, CD20.1.3; L39. P: D,F,z0 specify fixed joint and separating doses
and the entering binding reference. E: h_doses_joint and h_doses_separate
are the positive fixed-dose conditions. Every finite cycle retains exactly
the printed multiplier to the m-th power times the initial displacement.
Both end-of-separation and end-of-joint limits are derived. These are affine
reference limits on the realized clock and assert no stationary mind law. -/
theorem separatingPractice_cycle_limits (D F z0 : ℝ)
    (h_doses_joint : 0 < D) (h_doses_separate : 0 < F) :
    (∀ m : ℕ, ((bindingCycle D F)^[m]) z0 =
      bindingSeparationLimit D F+Real.exp (-(D+F))^m*(z0-bindingSeparationLimit D F)) ∧
    Tendsto (fun m : ℕ ↦ ((bindingCycle D F)^[m]) z0) atTop
      (𝓝 (bindingSeparationLimit D F)) ∧
    Tendsto (fun m : ℕ ↦ 1-(1-((bindingCycle D F)^[m]) z0)*Real.exp (-D)) atTop
      (𝓝 (bindingJointLimit D F)) := by
  let q := Real.exp (-(D+F))
  have hq := binding_cycle_multiplier h_doses_joint h_doses_separate
  have hd : 1-q ≠ 0 := ne_of_gt (sub_pos.mpr hq.2)
  have hex : q = Real.exp (-F)*Real.exp (-D) := by
    dsimp [q]
    rw [show -(D+F) = -F + -D by ring,Real.exp_add]
  have hfixed : bindingCycle D F (bindingSeparationLimit D F) = bindingSeparationLimit D F := by
    dsimp [bindingCycle,bindingSeparationLimit]
    change Real.exp (-F)*(1-(1-Real.exp (-F)*(1-Real.exp (-D))/(1-q))*Real.exp (-D)) =
      Real.exp (-F)*(1-Real.exp (-D))/(1-q)
    field_simp [hd]
    rw [hex]
    ring
  have hlinear (z : ℝ) : bindingCycle D F z =
      bindingSeparationLimit D F+q*(z-bindingSeparationLimit D F) := by
    have he : bindingCycle D F z-bindingCycle D F (bindingSeparationLimit D F) =
        q*(z-bindingSeparationLimit D F) := by dsimp [bindingCycle]; rw [hex]; ring
    rw [hfixed] at he
    linarith
  have hfinite (m : ℕ) : ((bindingCycle D F)^[m]) z0 =
      bindingSeparationLimit D F+q^m*(z0-bindingSeparationLimit D F) := by
    induction m with
    | zero => simp
    | succ m hm => rw [Function.iterate_succ_apply',hlinear,hm,pow_succ]; ring
  have hpow : Tendsto (fun m : ℕ ↦ q^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
  have hlim : Tendsto (fun m : ℕ ↦ ((bindingCycle D F)^[m]) z0) atTop
      (𝓝 (bindingSeparationLimit D F)) := by
    simp_rw [hfinite]
    simpa using tendsto_const_nhds.add (hpow.mul_const (z0-bindingSeparationLimit D F))
  refine ⟨hfinite,hlim,?_⟩
  have ht : Tendsto (fun m : ℕ ↦ 1-(1-((bindingCycle D F)^[m]) z0)*Real.exp (-D)) atTop
      (𝓝 (1-(1-bindingSeparationLimit D F)*Real.exp (-D))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.sub hlim).mul_const (Real.exp (-D)))
  have heq : 1-(1-bindingSeparationLimit D F)*Real.exp (-D) = bindingJointLimit D F := by
    change 1-(1-Real.exp (-F)*(1-Real.exp (-D))/(1-q))*Real.exp (-D) =
      (1-Real.exp (-D))/(1-q)
    field_simp [hd]
    rw [hex]
    ring
  rw [heq] at ht
  exact ht

/-- 23.16, CD20.1.4; L39. P: D,F,z are fixed doses and a desired wrong-link
ceiling. E: hD,hF,hz0,hz1 are the entry's positive doses and 0<z<1. The first
strict iff is the post-separation test, the second the stronger end-of-joint
(and thus all-cycle) test. The logarithmic constants are exactly those in
the proof. The two tests are not interchanged. -/
theorem separatingPractice_strict_cycle_margins (D F z : ℝ)
    (hD : 0 < D) (hF : 0 < F) (hz0 : 0 < z) (hz1 : z < 1) :
    (bindingSeparationLimit D F < z ↔
      Real.log ((1-(1-z)*Real.exp (-D))/z) < F) ∧
    (bindingJointLimit D F < z ↔
      D < Real.log ((1-z*Real.exp (-F))/(1-z))) := by
  let u := Real.exp (-D)
  let v := Real.exp (-F)
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hv1 : v < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq : Real.exp (-(D+F)) = u*v := by
    dsimp [u,v]
    rw [show -(D+F) = -D + -F by ring,Real.exp_add]
  have hd : 0 < 1-u*v := by nlinarith
  have hA : 0 < 1-(1-z)*u := by nlinarith
  have hB : 0 < 1-z*v := by nlinarith
  have heF : v*Real.exp F = 1 := by dsimp [v]; rw [← Real.exp_add]; simp
  have heD : u*Real.exp D = 1 := by dsimp [u]; rw [← Real.exp_add]; simp
  constructor
  · rw [bindingSeparationLimit,hq,div_lt_iff₀ hd,
      Real.log_lt_iff_lt_exp (div_pos hA hz0),div_lt_iff₀ hz0]
    change v*(1-u) < z*(1-u*v) ↔ 1-(1-z)*u < Real.exp F*z
    have heq : (z*(1-u*v)-v*(1-u))*Real.exp F = Real.exp F*z-(1-(1-z)*u) := by
      calc
        _ = Real.exp F*z-(v*Real.exp F)*(z*u+1-u) := by ring
        _ = _ := by rw [heF]; ring
    constructor
    · intro h
      have hh := mul_pos (sub_pos.mpr h) (Real.exp_pos F)
      rw [heq] at hh
      linarith
    · intro h
      have hh : 0 < (z*(1-u*v)-v*(1-u))*Real.exp F := by rw [heq]; linarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_right (Real.exp_pos F)).mp hh)
  · rw [bindingJointLimit,hq,div_lt_iff₀ hd,
      Real.lt_log_iff_exp_lt (div_pos hB (sub_pos.mpr hz1)),
      lt_div_iff₀ (sub_pos.mpr hz1)]
    change 1-u < z*(1-u*v) ↔ Real.exp D*(1-z) < 1-z*v
    have heq : (z*(1-u*v)-(1-u))*Real.exp D = (1-z*v)-Real.exp D*(1-z) := by
      calc
        _ = (u*Real.exp D)*(1-z*v)-Real.exp D*(1-z) := by ring
        _ = _ := by rw [heD]; ring
    constructor
    · intro h
      have hh := mul_pos (sub_pos.mpr h) (Real.exp_pos D)
      rw [heq] at hh
      linarith
    · intro h
      have hh : 0 < (z*(1-u*v)-(1-u))*Real.exp D := by rw [heq]; linarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_right (Real.exp_pos D)).mp hh)

/-- 23.16, receiver exposure; L39. P: E is an arbitrary admitted own-noise
experiment and omega,i,t choose its realized receiver clock. E: hz is the
positive retained fraction. Admission supplies beta>0. The homogeneous
retained fraction is at least z exactly when the unweighted gain/activity
dose is at most -log(z)/beta. The complete native forcing and innovation
are separate terms in own_maintenance, not silently deleted writers. -/
theorem separatingPractice_receiver_exposure
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (t z : ℝ) (hz : 0 < z) :
    z ≤ doseRetention (ProjectedHistory.loss (E.supportHistory ω) i) t ↔
      (∫ s in (0 : ℝ)..t, (E.supportHistory ω).gain s*(E.supportHistory ω).x s i) ≤
        -Real.log z/E.mind.drift.β := by
  have he : (∫ s in (0 : ℝ)..t, ProjectedHistory.loss (E.supportHistory ω) i s) =
      E.mind.drift.β*∫ s in (0 : ℝ)..t,
        (E.supportHistory ω).gain s*(E.supportHistory ω).x s i := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    unfold ProjectedHistory.loss
    change (E.supportHistory ω).gain s*(E.mind.drift.β*(E.supportHistory ω).x s i) = _
    ring
  have hβ : 0 < E.mind.drift.β := E.admission.binding_positive
  rw [doseRetention,he,← Real.log_le_iff_le_exp hz,le_div_iff₀ hβ]
  constructor <;> intro hh <;> linarith


/-- 23.16, CD20.1.1--2; L39. P: E,omega,i,j,scale,ell choose an admitted
own-noise path, actual relation, fixed scaling and nominated phase target;
D,F,z are reference doses and its incoming coordinate. E: h_scale is the
entry's positive scale. The complete native coefficient splits into binding
and the printed prediction/presence remainder at every time. The evaluated
joint and separating reference flows have their defining derivatives and
compose to the displayed affine map, without holding a native coefficient. -/
theorem separatingPractice_binding_reference
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    (scale ell D F z : ℝ) (h_scale : 0 < scale) :
    (∀ s : ℝ,
      assembledDrift E.mind.drift ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (i,j))/scale =
      (ell-(E.supportHistory ω).W s i j/scale)*ProjectedHistory.loss (E.supportHistory ω) i s+
        (1-E.mind.drift.β)*(E.supportHistory ω).gain s*(E.supportHistory ω).p s j*
          actualError (E.supportHistory ω) i s/scale+
        ProjectedHistory.loss (E.supportHistory ω) i s*((E.supportHistory ω).p s j/scale-ell)) ∧
    (∀ d : ℝ, HasDerivAt (fun d ↦ 1-(1-z)*Real.exp (-d))
      (1-(1-(1-z)*Real.exp (-d))) d) ∧
    (∀ f : ℝ, HasDerivAt (fun f ↦ z*Real.exp (-f)) (-z*Real.exp (-f)) f) ∧
    Real.exp (-F)*(1-(1-z)*Real.exp (-D)) =
      Real.exp (-(D+F))*z+Real.exp (-F)*(1-Real.exp (-D)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s
    let G := E.supportHistory ω
    change assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j))/scale =
      (ell-G.W s i j/scale)*ProjectedHistory.loss G i s+
        (1-G.data.β)*G.gain s*G.p s j*actualError G i s/scale+
        ProjectedHistory.loss G i s*(G.p s j/scale-ell)
    simp only [assembledDrift,Sum.elim_inl,ProjectedHistory.loss,
      PhysicalGlobalData.W,PhysicalGlobalData.p,PhysicalGlobalData.r,
      PhysicalGlobalData.x,PhysicalGlobalData.gain,actualError]
    field_simp [ne_of_gt h_scale]
    ring
  · intro d
    have hd := ((((hasDerivAt_id d).neg).exp).const_mul (1-z)).const_sub 1
    simp only [Pi.neg_apply,id_eq] at hd
    convert hd using 1
    ring
  · intro f
    have hd := (((hasDerivAt_id f).neg).exp).const_mul z
    simp only [Pi.neg_apply,id_eq] at hd
    convert hd using 1
    ring
  · rw [show -(D+F) = -F + -D by ring,Real.exp_add]
    ring


/-- 21.18, 2.2; L39. P: E,omega,h,p,t,mu and w choose an arbitrary admitted
own-noise experiment, hidden receiver, perspective cue, training horizon,
overprediction margin and required inhibition. E: ht,h_mu,
h_overprediction,h_noise and h_training are precisely the displayed full
training enclosure, cumulative innovation and strict weighted-dose tests.
Both native writers, actual gain, complete other predictors and surprise
remain in the coefficient. A negative trained relation is derived. -/
theorem perspective_inhibitory_acquisition
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (h p : Fin N)
    (mu : ℝ → ℝ) {t w noise : ℝ} (ht : 0 ≤ t) (hw : 0 < w)
    (h_mu : IntervalIntegrable (fun s ↦ (1-E.mind.drift.β)*
      (E.supportHistory ω).gain s*(E.supportHistory ω).p s p*mu s) volume 0 t)
    (h_overprediction : ∀ s ∈ Icc 0 t,
      E.mind.drift.β*(E.supportHistory ω).x s h+
        (1-E.mind.drift.β)*mu s ≤
      (1-E.mind.drift.β)*((∑ l ∈ Finset.univ.erase p,
        (E.supportHistory ω).W s h l*(E.supportHistory ω).x s l)-
        E.mind.drift.drive ((E.supportHistory ω).input s h)
          ((E.supportHistory ω).pulse s h) (mindValue ((E.supportHistory ω).state s) h)))
    (h_noise : ∀ s ∈ Icc 0 t,
      |(E.supportHistory ω).driver s.toNNReal (.inl (h,p))| ≤ noise)
    (h_training : doseRetention (nativeWriterLoss (E.supportHistory ω) h p) t*
      (E.supportHistory ω).W 0 h p+w+2*noise <
      ∫ s in (0 : ℝ)..t, doseKernel (nativeWriterLoss (E.supportHistory ω) h p) t s*
        ((1-E.mind.drift.β)*(E.supportHistory ω).gain s*(E.supportHistory ω).p s p*mu s)) :
    (E.supportHistory ω).W t h p < -w ∧ (E.supportHistory ω).W t h p < 0 := by
  let G := E.supportHistory ω
  have hm (s : ℝ) : 0 < G.gain s := ProjectedHistory.own_gain_pos E ω s
  have hp (s : ℝ) : 0 ≤ G.p s p :=
    E.admission.presence_nonnegative _ ((G.realPath s).property.2 p)
  have hb0 : 0 ≤ G.data.β := E.admission.binding_positive.le
  have hb1 : 0 ≤ 1-G.data.β := sub_nonneg.mpr E.admission.binding_lt_one.le
  have hl (s : ℝ) : 0 ≤ nativeWriterLoss G h p s := by
    unfold nativeWriterLoss writerLoss
    exact mul_nonneg (hm s).le (add_nonneg
      (mul_nonneg (mul_nonneg hb1 (hp s)) ((G.realPath s).property.1 p))
      (mul_nonneg hb0 ((G.realPath s).property.1 h)))
  have hF (s : ℝ) (hs : s ∈ Icc 0 t) : nativeWriterForcing G h p s ≤
      -((1-G.data.β)*G.gain s*G.p s p*mu s) := by
    have he := h_overprediction s hs
    have hb : (1-G.data.β)*(G.data.drive (G.input s h) (G.pulse s h)
      (mindValue (G.state s) h)-(∑ l ∈ Finset.univ.erase p,G.W s h l*G.x s l))+
        G.data.β*G.x s h ≤ -(1-G.data.β)*mu s := by
      change G.data.β*G.x s h+(1-G.data.β)*mu s ≤
        (1-G.data.β)*((∑ l ∈ Finset.univ.erase p,G.W s h l*G.x s l)-
          G.data.drive (G.input s h) (G.pulse s h) (mindValue (G.state s) h)) at he
      linarith
    have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg (hm s).le (hp s))
    dsimp [nativeWriterForcing,writerForcing]
    nlinarith
  have hμ := nativeWriterLoss_integrable G h p ht
  have hn := damped_noise_bound ht hμ (fun s _ ↦ hl s)
    (show ContinuousOn (fun s ↦ G.driver s.toNNReal (.inl (h,p))) (Icc 0 t) by fun_prop)
    (by simpa only [Real.norm_eq_abs] using h_noise)
  have hn0 : 0 ≤ noise := (abs_nonneg _).trans (h_noise 0 ⟨le_rfl,ht⟩)
  have hn' : G.driver t.toNNReal (.inl (h,p))-
      (∫ s in (0 : ℝ)..t, doseKernel (nativeWriterLoss G h p) t s*nativeWriterLoss G h p s*
        G.driver s.toNNReal (.inl (h,p))) ≤ 2*noise := by
    have hh := (abs_le.mp hn).2
    exact hh.trans (by
      have hp := (Real.exp_pos (-∫ s in (0 : ℝ)..t,nativeWriterLoss G h p s)).le
      change 0 ≤ doseRetention (nativeWriterLoss G h p) t at hp
      nlinarith)
  have hi := intervalIntegral.integral_mono_on ht
    ((nativeWriterForcing_integrable G h p ht).continuousOn_mul (doseKernel_continuousOn hμ))
    (h_mu.neg.continuousOn_mul (doseKernel_continuousOn hμ))
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hF s hs) (doseKernel_pos _ _ _).le)
  have hi' : (∫ s in (0 : ℝ)..t, doseKernel (nativeWriterLoss G h p) t s*
      nativeWriterForcing G h p s) ≤
      -(∫ s in (0 : ℝ)..t, doseKernel (nativeWriterLoss G h p) t s*
        ((1-G.data.β)*G.gain s*G.p s p*mu s)) := by
    convert hi using 1
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    change -(doseKernel (nativeWriterLoss G h p) t s*
      ((1-G.data.β)*G.gain s*G.p s p*mu s)) =
      doseKernel (nativeWriterLoss G h p) t s*(-((1-G.data.β)*G.gain s*G.p s p*mu s))
    ring
  have he := nativeWriter_kernel G h p ht
  change doseRetention (nativeWriterLoss G h p) t*G.W 0 h p+w+2*noise <
    ∫ s in (0 : ℝ)..t, doseKernel (nativeWriterLoss G h p) t s*
      ((1-G.data.β)*G.gain s*G.p s p*mu s) at h_training
  have hn : G.W t h p < -w := by linarith only [he, hi', hn', h_training]
  exact ⟨hn,by linarith⟩

/-- 21.18, 2.3; L39. P: d,u,q,s,h,v,p,U_hidden,U_visible,zeta are complete
coefficient/state data and the declared cue decomposition and margin.
E: h_rectified, h_hidden, h_visible, h_raw_hidden, h_raw_visible,
h_positive_hidden, h_positive_visible and h_support are the named rectified
positive branches, complete other-input decompositions and support test.
The common full pool is retained. Its exact target difference and the
certified lower advantage are derived without fixing either learned row. -/
theorem perspective_complete_support
    {N n : ℕ} {T Λ : Type*}
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (h v p : Fin N)
    (U_hidden U_visible zeta : ℝ)
    (h_rectified : ∀ z, d.transform.ψ z = max z 0)
    (h_hidden : rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) h =
        U_hidden+mindRelation s h p*mindActivity s p)
    (h_visible : rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) v =
        U_visible+mindRelation s v p*mindActivity s p)
    (h_raw_hidden : 0 ≤ U_hidden+mindRelation s h p*mindActivity s p)
    (h_raw_visible : 0 ≤ U_visible+mindRelation s v p*mindActivity s p)
    (h_positive_hidden : d.activity.g < assembledInputs d u q s h/
      pool d.activity.σ (assembledInputs d u q s))
    (h_positive_visible : d.activity.g < assembledInputs d u q s v/
      pool d.activity.σ (assembledInputs d u q s))
    (h_support : zeta*pool d.activity.σ (assembledInputs d u q s) ≤
      (mindRelation s v p-mindRelation s h p)*mindActivity s p-(U_hidden-U_visible)) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h =
      ((mindRelation s v p-mindRelation s h p)*mindActivity s p-(U_hidden-U_visible))/
        pool d.activity.σ (assembledInputs d u q s) ∧
    zeta ≤ normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h := by
  have hP := pool_pos d.activity.σ (assembledInputs d u q s) d.activity.σ_pos
    (fun j ↦ d.transform.nonneg _)
  have hH : assembledInputs d u q s h = U_hidden+mindRelation s h p*mindActivity s p := by
    rw [assembledInputs,h_rectified,h_hidden,max_eq_left h_raw_hidden]
  have hV : assembledInputs d u q s v = U_visible+mindRelation s v p*mindActivity s p := by
    rw [assembledInputs,h_rectified,h_visible,max_eq_left h_raw_visible]
  have he : normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h =
      ((mindRelation s v p-mindRelation s h p)*mindActivity s p-(U_hidden-U_visible))/
        pool d.activity.σ (assembledInputs d u q s) := by
    rw [normalizedTarget,normalizedTarget,max_eq_left (sub_pos.mpr h_positive_visible).le,
      max_eq_left (sub_pos.mpr h_positive_hidden).le,hH,hV]
    ring
  exact ⟨he,by rw [he]; exact (le_div_iff₀ hP).mpr h_support⟩


/-- Every other predictor and both direct drives in the full cue split. -/
def perspectiveOtherInput {N n : ℕ} {T Λ : Type*}
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i cue : Fin N) : ℝ :=
  d.drive (u i) (q i) (mindValue s i)+d.residue (mindTrace s i)+
    ∑ l ∈ Finset.univ.erase cue,mindRelation s i l*mindActivity s l

/-- 2.3 with the complete native input decomposition derived, rather than
supplied. The hypotheses are the rectified positive branches and the full
coefficient/pool margin. All other predictors, values and modes remain. -/
theorem perspective_support_from_native_inputs
    {N n : ℕ} {T Λ : Type*}
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (h v cue : Fin N) (zeta : ℝ)
    (h_zeta : 0 < zeta)
    (h_rectified : ∀ z, d.transform.ψ z = max z 0)
    (h_raw_hidden : 0 ≤ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) h)
    (h_raw_visible : 0 ≤ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) v)
    (h_positive_hidden : d.activity.g < assembledInputs d u q s h/pool d.activity.σ (assembledInputs d u q s))
    (h_positive_visible : d.activity.g < assembledInputs d u q s v/pool d.activity.σ (assembledInputs d u q s))
    (h_margin : zeta*pool d.activity.σ (assembledInputs d u q s) ≤
      (mindRelation s v cue-mindRelation s h cue)*mindActivity s cue-
        (perspectiveOtherInput d u q s h cue-perspectiveOtherInput d u q s v cue)) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h =
      ((mindRelation s v cue-mindRelation s h cue)*mindActivity s cue-
        (perspectiveOtherInput d u q s h cue-perspectiveOtherInput d u q s v cue))/
          pool d.activity.σ (assembledInputs d u q s) ∧
    zeta ≤ normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h ∧
    0 < normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h := by
  have hsplit (i : Fin N) : rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i =
        perspectiveOtherInput d u q s i cue+mindRelation s i cue*mindActivity s cue := by
    have he := Finset.sum_erase_add _ (fun l ↦ mindRelation s i l*mindActivity s l) (Finset.mem_univ cue)
    dsimp only [rawInput,perspectiveOtherInput]
    rw [← he]
    ring
  have hr := perspective_complete_support d u q s h v cue _ _ zeta h_rectified
    (hsplit h) (hsplit v) (by rw [← hsplit]; exact h_raw_hidden)
    (by rw [← hsplit]; exact h_raw_visible) h_positive_hidden h_positive_visible h_margin
  exact ⟨hr.1,hr.2,h_zeta.trans_le hr.2⟩

/-- The full-pool support test including every clipped branch and admitted
transform. This is a coefficient test, not a supplied target inequality. -/
theorem perspective_support_all_branches
    {N n : ℕ} {T Λ : Type*}
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (h v : Fin N) (zeta : ℝ)
    (h_margin : zeta*pool d.activity.σ (assembledInputs d u q s) ≤
      max (assembledInputs d u q s v-d.activity.g*pool d.activity.σ (assembledInputs d u q s)) 0-
      max (assembledInputs d u q s h-d.activity.g*pool d.activity.σ (assembledInputs d u q s)) 0) :
    zeta ≤ normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h := by
  let P := pool d.activity.σ (assembledInputs d u q s)
  have hp : 0 < P := pool_pos _ _ d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  have he (i : Fin N) : normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i =
      max (assembledInputs d u q s i-d.activity.g*P) 0/P := by
    unfold normalizedTarget
    change max (_/P-d.activity.g) 0 = _
    rw [show assembledInputs d u q s i/P-d.activity.g =
      (assembledInputs d u q s i-d.activity.g*P)/P by field_simp]
    simpa only [zero_div] using max_div_div_right hp.le
      (assembledInputs d u q s i-d.activity.g*P) 0
  rw [he v,he h,←sub_div,le_div_iff₀ hp]
  exact h_margin

/-- 21.18, 2.4; L39. P: R is a verified complete continuing reference,
h and v the hidden and visible candidates, zeta the full target advantage,
tc and t its correction interval and dc its entering deficit. E: h0, ht,
hH, h_enter, h_zeta and h_support are its domain, entering state and full
support enclosure. Activity reflection is removed by the existing inward
reference theorem. The complete convolution lower bound is derived; value
coordinates retain their independent, moving reference equations. -/
theorem perspective_accumulated_support
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (h v : Fin N) (zeta : ℝ → ℝ)
    {tc t dc : ℝ} (h0 : 0 ≤ tc) (ht : tc ≤ t) (hH : t ≤ H)
    (h_enter : mindActivity (R.path.IccExtend H.coe_nonneg tc) v-
      mindActivity (R.path.IccExtend H.coe_nonneg tc) h = -dc)
    (h_zeta : IntervalIntegrable zeta volume tc t)
    (h_support : ∀ s ∈ Icc tc t, zeta s ≤ R.target v s-R.target h s) :
    -dc*Real.exp (-d.activity.ν*(t-tc))+
      d.activity.ν*(∫ s in tc..t, Real.exp (-d.activity.ν*(t-s))*zeta s) ≤
    mindActivity (R.path.IccExtend H.coe_nonneg t) v-
      mindActivity (R.path.IccExtend H.coe_nonneg t) h := by
  have hv := learningReference_activity_shift R v h0 ht hH
  have hh := learningReference_activity_shift R h h0 ht hH
  have hs (i : Fin N) := (learningReference_target_integrable R i).mono_set (by
    rw [uIcc_of_le ht,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc h0 hH)
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-d.activity.ν*(t-s))) := by fun_prop
  have hm := intervalIntegral.integral_mono_on ht
    (h_zeta.continuousOn_mul hc.continuousOn)
    (((hs v).sub (hs h)).continuousOn_mul hc.continuousOn)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (h_support s hs) (Real.exp_pos _).le)
  have he : (∫ s in tc..t,Real.exp (-d.activity.ν*(t-s))*(R.target v s-R.target h s)) =
      (∫ s in tc..t,Real.exp (-d.activity.ν*(t-s))*R.target v s)-
      (∫ s in tc..t,Real.exp (-d.activity.ν*(t-s))*R.target h s) := by
    convert intervalIntegral.integral_sub
      ((hs v).continuousOn_mul hc.continuousOn) ((hs h).continuousOn_mul hc.continuousOn) using 1
    congr 1
    funext s
    ring
  rw [he] at hm
  change (R.path.IccExtend H.coe_nonneg tc) (.inr (.inl v))-
    (R.path.IccExtend H.coe_nonneg tc) (.inr (.inl h)) = -dc at h_enter
  change _ ≤ (R.path.IccExtend H.coe_nonneg t) (.inr (.inl v))-
    (R.path.IccExtend H.coe_nonneg t) (.inr (.inl h))
  have hen := congrArg (fun z ↦ Real.exp (-d.activity.ν*(t-tc))*z) h_enter
  nlinarith only [hv,hh,hen,mul_le_mul_of_nonneg_left hm d.activity.ν_pos.le]

/-- 21.18, 2.5; L39. P: nu,dc,zeta are the diagnostic rate, initial
deficit and held positive target gap. E: hnu,hdc,hzeta are precisely its
positive-rate, nonnegative-deficit and positive-gap domain. The lag is
nonnegative, the displayed gap starts at minus dc, solves the held-gap
relaxation, and vanishes exactly at log(1+dc/zeta)/nu. No general selection
time, held native value bank or mean response time is asserted. -/
theorem perspective_diagnostic_lag (nu dc zeta : ℝ)
    (hnu : 0 < nu) (hdc : 0 ≤ dc) (hzeta : 0 < zeta) :
    let lag := Real.log (1+dc/zeta)/nu
    let gap := fun a : ℝ ↦ zeta-(dc+zeta)*Real.exp (-nu*a)
    0 ≤ lag ∧ gap 0 = -dc ∧
    (∀ a, HasDerivAt gap (nu*(zeta-gap a)) a) ∧
    (∀ a, gap a = 0 ↔ a = lag) := by
  dsimp only
  have hz : 0 < dc+zeta := by linarith
  have hr : 0 < 1+dc/zeta := by positivity
  refine ⟨div_nonneg (Real.log_nonneg (by linarith [div_nonneg hdc hzeta.le])) hnu.le,by simp,?_,?_⟩
  · intro a
    have hd := (((hasDerivAt_id a).const_mul (-nu)).exp.const_mul (dc+zeta)).const_sub zeta
    simp only [id_eq,mul_one] at hd
    convert hd using 1
    ring
  · intro a
    constructor
    · intro ha
      have he : Real.exp (-nu*a) = zeta/(dc+zeta) := by
        apply (eq_div_iff hz.ne').mpr
        nlinarith
      have hl := congrArg Real.log he
      rw [Real.log_exp,Real.log_div hzeta.ne' hz.ne'] at hl
      have hratio : 1+dc/zeta = (dc+zeta)/zeta := by field_simp; ring
      rw [hratio,Real.log_div hz.ne' hzeta.ne']
      apply (eq_div_iff hnu.ne').mpr
      linarith
    · rintro rfl
      have harg : -nu*(Real.log (1+dc/zeta)/nu) = -Real.log (1+dc/zeta) := by field_simp
      rw [harg,Real.exp_neg,Real.exp_log hr]
      field_simp
      ring


/-- 21.18, native two-step certificate; L39. Every hypothesis before the
six gaze/selection tests is P or E exactly as in full_reference_event.
P: gaze,select,Lg,Ug,Ls,Us specify distinct calibrated motor routes and bins.
E: h_windows and the six arbitrary-state guard/score inequalities are the
complete gaze, selection and all-attention-mode event margins in the full
moving reference ball. Both native records and the next release are derived
on the common measurable own-noise event, with the original failure bill. -/
theorem perspective_native_sequence
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (R : Ω → LearningReference E.mind.drift H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance : ℝ}
    (h_allowance : ∀ c, 0 < allowance c)
    (h_stream : MeasurableSet stream) {failure : ℝ}
    (h_mass : 1-failure ≤ E.ground.μ.real stream)
    (h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (h_d0 : 0 ≤ d0) (h_L : 0 ≤ L) (h_delta : 0 ≤ delta)
    (h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing E.mind.drift H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (gaze select : Fin N) {Lg Ug Ls Us : ℝ}
    (h_windows : 0 ≤ Lg ∧ Lg ≤ Ug ∧ Ug+E.mind.pause false ≤ Ls ∧ Ls ≤ Us ∧ Us ≤ H)
    (gaze_before : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) < Lg →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, (E.supportHistory ω).reads.guards false s j < 0)
    (gaze_qualifies : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) = Ug →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      0 ≤ (E.supportHistory ω).reads.guards false s gaze)
    (gaze_dominates : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ∈ Icc Lg Ug →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, j ≠ gaze → 0 ≤ (E.supportHistory ω).reads.guards false s j →
      0 ≤ (E.supportHistory ω).reads.guards false s gaze ∧
      (E.supportHistory ω).reads.scores false s j < (E.supportHistory ω).reads.scores false s gaze)
    (select_before : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      Lg+E.mind.pause false ≤ (t : ℝ) → (t : ℝ) < Ls →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, (E.supportHistory ω).reads.guards false s j < 0)
    (select_qualifies : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) = Us →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      0 ≤ (E.supportHistory ω).reads.guards false s select)
    (select_dominates : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ∈ Icc Ls Us →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, j ≠ select → 0 ≤ (E.supportHistory ω).reads.guards false s j →
      0 ≤ (E.supportHistory ω).reads.guards false s select ∧
      (E.supportHistory ω).reads.scores false s j < (E.supportHistory ω).reads.scores false s select) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : ℝ≥0, t ≤ H → ∀ c, |(E.supportHistory ω).driver t c| < allowance c) ∧
        ∃ tg ∈ Icc Lg Ug, ∃ ts ∈ Icc Ls Us,
          E.supportRecord H false 0 ω = (tg,Sum.inl gaze) ∧
          ((E.supportHistory ω).native H false).release 1 = tg+E.mind.pause false ∧
          E.supportRecord H false 1 ω = (ts,Sum.inl select) := by
  obtain ⟨good,hm,hs,hp,hg⟩ := E.full_reference_event H hH R stream allowance loading mismatch
    h_allowance h_stream h_mass h_start h_d0 h_L h_delta h_mismatch h_budget h_drift h_loading h_clearance
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ?_⟩
  let G := E.supportHistory ω
  have hgap (t : HorizonTime (H : ℝ)) : ‖G.state t-(R ω).path t‖ ≤ clearance :=
    ((hg ω hω).2.1 t).2.le
  have h0 : 0 ≤ Ug := h_windows.1.trans h_windows.2.1
  have hUs : 0 ≤ Us := by linarith [E.admission.pause_positive false]
  have hUgH : Ug ≤ H := by linarith [E.admission.pause_positive false]
  have hr0 := (G.native H false).initial_release
  obtain ⟨tg,htg,hev⟩ := native_first_certificate ((G.native H false).search 0) gaze
    (by rw [hr0]; exact h0) hUgH
    (fun t hrt htl j ↦ by
      have ht0 : 0 ≤ t := by simpa only [hr0] using hrt
      have htH : t ≤ H := htl.le.trans (h_windows.2.1.trans hUgH)
      exact gaze_before ω (hs hω) ⟨t,ht0,htH⟩ htl (G.realPath t) (hgap ⟨t,ht0,htH⟩) j)
    (gaze_qualifies ω (hs hω) ⟨Ug,h0,hUgH⟩ rfl (G.realPath Ug) (hgap ⟨Ug,h0,hUgH⟩))
    (fun t ht j hj hq ↦ gaze_dominates ω (hs hω)
      ⟨t,h_windows.1.trans ht.1,ht.2.trans hUgH⟩ ht (G.realPath t) (hgap ⟨t,h_windows.1.trans ht.1,ht.2.trans hUgH⟩) j hj hq)
  have hrelease : (G.native H false).release 1 = tg+E.mind.pause false :=
    (G.native H false).next_release 0 tg gaze hev
  have hrL : Lg+E.mind.pause false ≤ (G.native H false).release 1 := by
    rw [hrelease]; linarith [htg.1]
  have hrUs : (G.native H false).release 1 ≤ Us := by
    rw [hrelease]; linarith [htg.2,h_windows.2.2.1,h_windows.2.2.2.1]
  have hrnonneg : 0 ≤ (G.native H false).release 1 := by
    rw [hrelease]; linarith [htg.1,E.admission.pause_positive false,h_windows.1]
  obtain ⟨ts,hts,hevs⟩ := native_first_certificate ((G.native H false).search 1) select
    hrUs h_windows.2.2.2.2
    (fun t hrt htl j ↦ by
      have htH : t ≤ H := htl.le.trans (h_windows.2.2.2.1.trans h_windows.2.2.2.2)
      exact select_before ω (hs hω) ⟨t,hrnonneg.trans hrt,htH⟩ (hrL.trans hrt) htl
        (G.realPath t) (hgap ⟨t,hrnonneg.trans hrt,htH⟩) j)
    (select_qualifies ω (hs hω) ⟨Us,hUs,h_windows.2.2.2.2⟩ rfl (G.realPath Us) (hgap ⟨Us,hUs,h_windows.2.2.2.2⟩))
    (fun t ht j hj hq ↦ select_dominates ω (hs hω)
      ⟨t,by linarith [ht.1,E.admission.pause_positive false,h_windows.1,h_windows.2.1,h_windows.2.2.1],
        ht.2.trans h_windows.2.2.2.2⟩ ht (G.realPath t) (hgap ⟨t,by linarith [ht.1,E.admission.pause_positive false,h_windows.1,h_windows.2.1,h_windows.2.2.1],ht.2.trans h_windows.2.2.2.2⟩) j hj hq)
  exact ⟨(hg ω hω).1,(hg ω hω).2.2,tg,htg,ts,hts,
    (E.support_record_event_iff H false 0 ω tg gaze).mpr hev,hrelease,
    (E.support_record_event_iff H false 1 ω ts select).mpr hevs⟩


/-- 21.18, 2.5; L39. P: E,R,h,v,tc,dc,zeta are the admitted mind and its
verified full reference with entering deficit at cue-effective time tc.
E: htc,hdc,hzeta,h_enter,h_gap,h_scores are precisely the interval,
nonnegative deficit, positive held target gap, entering state and matched
value-score diagnostic conditions. Every activity and score equality is
derived on that comparison, and the unique equality lag is fully evaluated.
No target or value score is held in the native two-step theorem. -/
theorem perspective_diagnostic_reference
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference E.mind.drift H) (h v : Fin N)
    {tc dc zeta : ℝ} (htc : tc ∈ Icc (0 : ℝ) H) (hdc : 0 ≤ dc) (hzeta : 0 < zeta)
    (h_enter : mindActivity (R.realPath tc).val v-mindActivity (R.realPath tc).val h = -dc)
    (h_gap : ∀ s ∈ Icc tc (H : ℝ), R.target v s-R.target h s = zeta)
    (h_scores : ∀ s ∈ Icc tc (H : ℝ),
      E.mind.reads.output (physicalReadState v (R.realPath s))-
        E.mind.reads.output (physicalReadState h (R.realPath s)) =
      mindActivity (R.realPath s).val v-mindActivity (R.realPath s).val h) :
    let nu := E.mind.drift.activity.ν
    let lag := Real.log (1+dc/zeta)/nu
    0 ≤ lag ∧ ∀ t ∈ Icc tc (H : ℝ),
      mindActivity (R.realPath t).val v-mindActivity (R.realPath t).val h =
        zeta-(dc+zeta)*Real.exp (-nu*(t-tc)) ∧
      E.mind.reads.output (physicalReadState v (R.realPath t))-
        E.mind.reads.output (physicalReadState h (R.realPath t)) =
        zeta-(dc+zeta)*Real.exp (-nu*(t-tc)) ∧
      (mindActivity (R.realPath t).val v = mindActivity (R.realPath t).val h ↔ t-tc = lag) := by
  dsimp only
  have hd := perspective_diagnostic_lag E.mind.drift.activity.ν dc zeta
    E.mind.drift.activity.ν_pos hdc hzeta
  refine ⟨hd.1,fun t ht ↦ ?_⟩
  have hv := learningReference_activity_shift R v htc.1 ht.1 ht.2
  have hh := learningReference_activity_shift R h htc.1 ht.1 ht.2
  have hi (i : Fin N) := (learningReference_target_integrable R i).mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc htc.1 ht.2)
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-E.mind.drift.activity.ν*(t-s))) := by fun_prop
  have he : (∫ s in tc..t,Real.exp (-E.mind.drift.activity.ν*(t-s))*R.target v s)-
      (∫ s in tc..t,Real.exp (-E.mind.drift.activity.ν*(t-s))*R.target h s) =
      zeta*(∫ s in tc..t,Real.exp (-E.mind.drift.activity.ν*(t-s))) := by
    rw [← intervalIntegral.integral_sub
      ((hi v).continuousOn_mul hc.continuousOn) ((hi h).continuousOn_mul hc.continuousOn),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hg := h_gap s ⟨hs.1,hs.2.trans ht.2⟩
    dsimp only
    nlinarith only [congrArg (fun z ↦ Real.exp (-E.mind.drift.activity.ν*(t-s))*z) hg]
  have hinit := congrArg (fun z ↦ Real.exp (-E.mind.drift.activity.ν*(t-tc))*z) h_enter
  have hex := exp_decay_integral E.mind.drift.activity.ν tc t
  have heq : mindActivity (R.realPath t).val v-mindActivity (R.realPath t).val h =
      zeta-(dc+zeta)*Real.exp (-E.mind.drift.activity.ν*(t-tc)) := by
    change (R.path.IccExtend H.coe_nonneg t) (.inr (.inl v))-
      (R.path.IccExtend H.coe_nonneg t) (.inr (.inl h)) = _
    change Real.exp (-E.mind.drift.activity.ν*(t-tc))*
      ((R.path.IccExtend H.coe_nonneg tc) (.inr (.inl v))-
        (R.path.IccExtend H.coe_nonneg tc) (.inr (.inl h))) = _ at hinit
    nlinarith only [hv,hh,hinit,congrArg (fun z ↦ E.mind.drift.activity.ν*z) he,
      congrArg (fun z ↦ zeta*z) hex]
  refine ⟨heq,(h_scores t ht).trans heq,?_⟩
  rw [← sub_eq_zero,heq]
  exact hd.2.2.2 (t-tc)

/-- 21.18, 2.4's complete read step. P: f,ell,Lv,a and the two physical
read states specify the primitive read, certified activity support and both
full value banks. E: hell,ha,hgap,h_activity,h_value are the named lower
activity slope and local value modulus. The actual signed score difference
is bounded below with the entire evolving bank difference charged. -/
theorem perspective_score_support {n : ℕ} {T : Type*} [Fintype T]
    (f : C(NativeReadState n T,ℝ)) (ell Lv a : ℝ)
    (v h : NativeReadState n T) (domain : Set (NativeReadState n T))
    (hv_domain : v ∈ domain) (hh_domain : h ∈ domain)
    (hm_domain : (⟨(h.val.1,v.val.2),h.property⟩ : NativeReadState n T) ∈ domain)
    (hell : 0 ≤ ell) (ha : 0 ≤ a)
    (hgap : a ≤ v.val.1-h.val.1)
    (h_activity : ∀ x y : ℝ≥0, y ≤ x → ∀ bank : Fin n → T → ℝ,
      (⟨((x : ℝ),bank),x.coe_nonneg⟩ : NativeReadState n T) ∈ domain →
      (⟨((y : ℝ),bank),y.coe_nonneg⟩ : NativeReadState n T) ∈ domain →
      ell*((x : ℝ)-y) ≤ f ⟨((x : ℝ),bank),x.coe_nonneg⟩-
        f ⟨((y : ℝ),bank),y.coe_nonneg⟩)
    (h_value : ∀ x : ℝ≥0, ∀ b c : Fin n → T → ℝ,
      (⟨((x : ℝ),b),x.coe_nonneg⟩ : NativeReadState n T) ∈ domain →
      (⟨((x : ℝ),c),x.coe_nonneg⟩ : NativeReadState n T) ∈ domain →
      |f ⟨((x : ℝ),b),x.coe_nonneg⟩-f ⟨((x : ℝ),c),x.coe_nonneg⟩| ≤ Lv*‖b-c‖) :
    ell*a-Lv*‖v.val.2-h.val.2‖ ≤ f v-f h := by
  have hx : h.val.1 ≤ v.val.1 := by linarith
  have hp := h_activity ⟨v.val.1,v.property⟩ ⟨h.val.1,h.property⟩ hx v.val.2 hv_domain hm_domain
  have hv := (abs_le.mp (h_value ⟨h.val.1,h.property⟩ v.val.2 h.val.2 hm_domain hh_domain)).1
  have hm := mul_le_mul_of_nonneg_left hgap hell
  change ell*(v.val.1-h.val.1) ≤ f v-f ⟨(h.val.1,v.val.2),h.property⟩ at hp
  change -(Lv*‖v.val.2-h.val.2‖) ≤ f ⟨(h.val.1,v.val.2),h.property⟩-f h at hv
  linarith

/-- 21.18, full correction; L39. All P/E enclosure hypotheses of the native
sequence are retained. P: hidden,visible,cue,mu,zeta,dc,ell,Lv,train,tc,w
select the calibrated object/cue rows, teaching margin, support, initial
deficit, read moduli and times. E: h_train,h_training_before,h_tc,h_ell,
h_mu,h_overprediction,h_training,h_enter,h_zeta,h_support_coefficients,h_read_activity,
h_read_value,h_support_before,h_pay are the entry's complete writer-dose,
support and value-adjusted payment tests before selection.
The inhibitory relation, accumulated support and entire evolving value bill,
native gaze and selection, their release, and exclusion of every earlier
eligible wrong selection are derived on one measurable own-noise event. -/
theorem perspective_complete_correction
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (R : Ω → LearningReference E.mind.drift H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance : ℝ}
    (h_allowance : ∀ c, 0 < allowance c)
    (h_stream : MeasurableSet stream) {failure : ℝ}
    (h_mass : 1-failure ≤ E.ground.μ.real stream)
    (h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (h_d0 : 0 ≤ d0) (h_L : 0 ≤ L) (h_delta : 0 ≤ delta)
    (h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing E.mind.drift H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (gaze select : Fin N) {Lg Ug Ls Us : ℝ}
    (h_windows : 0 ≤ Lg ∧ Lg ≤ Ug ∧ Ug+E.mind.pause false ≤ Ls ∧ Ls ≤ Us ∧ Us ≤ H)
    (gaze_before : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) < Lg →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, (E.supportHistory ω).reads.guards false s j < 0)
    (gaze_qualifies : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) = Ug →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      0 ≤ (E.supportHistory ω).reads.guards false s gaze)
    (gaze_dominates : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ∈ Icc Lg Ug →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, j ≠ gaze → 0 ≤ (E.supportHistory ω).reads.guards false s j →
      0 ≤ (E.supportHistory ω).reads.guards false s gaze ∧
      (E.supportHistory ω).reads.scores false s j < (E.supportHistory ω).reads.scores false s gaze)
    (select_before : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      Lg+E.mind.pause false ≤ (t : ℝ) → (t : ℝ) < Ls →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, (E.supportHistory ω).reads.guards false s j < 0)
    (select_qualifies : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) = Us →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      0 ≤ (E.supportHistory ω).reads.guards false s select)
    (select_dominates : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ∈ Icc Ls Us →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, j ≠ select → 0 ≤ (E.supportHistory ω).reads.guards false s j →
      0 ≤ (E.supportHistory ω).reads.guards false s select ∧
      (E.supportHistory ω).reads.scores false s j < (E.supportHistory ω).reads.scores false s select)
    (hidden visible cue : Fin N) (mu zeta : Ω → ℝ → ℝ) (dc : Ω → ℝ)
    (ell Lv train tc w : ℝ) (hw : 0 < w)
    (h_train : train ∈ Icc (0 : ℝ) H) (h_training_before : train ≤ Lg)
    (h_tc : tc ∈ Icc (0 : ℝ) H) (h_ell : 0 ≤ ell)
    (h_mu : ∀ ω ∈ stream, IntervalIntegrable (fun s ↦ (1-E.mind.drift.β)*
      (E.supportHistory ω).gain s*(E.supportHistory ω).p s cue*mu ω s) volume 0 train)
    (h_overprediction : ∀ ω ∈ stream, ∀ s ∈ Icc (0 : ℝ) train,
      E.mind.drift.β*(E.supportHistory ω).x s hidden+(1-E.mind.drift.β)*mu ω s ≤
      (1-E.mind.drift.β)*((∑ l ∈ Finset.univ.erase cue,
        (E.supportHistory ω).W s hidden l*(E.supportHistory ω).x s l)-
        E.mind.drift.drive ((E.supportHistory ω).input s hidden)
          ((E.supportHistory ω).pulse s hidden) (mindValue ((E.supportHistory ω).state s) hidden)))
    (h_training : ∀ ω ∈ stream,
      doseRetention (nativeWriterLoss (E.supportHistory ω) hidden cue) train*
        (E.supportHistory ω).W 0 hidden cue+w+2*allowance (.inl (hidden,cue)) <
      ∫ s in (0 : ℝ)..train, doseKernel (nativeWriterLoss (E.supportHistory ω) hidden cue) train s*
        ((1-E.mind.drift.β)*(E.supportHistory ω).gain s*(E.supportHistory ω).p s cue*mu ω s))
    (h_enter : ∀ ω ∈ stream,
      mindActivity ((R ω).realPath tc).val visible-mindActivity ((R ω).realPath tc).val hidden = -dc ω)
    (h_zeta : ∀ ω ∈ stream, IntervalIntegrable (zeta ω) volume tc H)
    (h_support_coefficients : ∀ ω ∈ stream, ∀ t ∈ Icc tc (H : ℝ),
      let d := E.mind.drift
      let s := ((R ω).realPath t).val
      let u := (R ω).input t
      let q := (R ω).mode t
      zeta ω t*pool d.activity.σ (assembledInputs d u q s) ≤
        max (assembledInputs d u q s visible-d.activity.g*pool d.activity.σ (assembledInputs d u q s)) 0-
        max (assembledInputs d u q s hidden-d.activity.g*pool d.activity.σ (assembledInputs d u q s)) 0)
    (readDomain : Set (NativeReadState n T))
    (h_read_domain : ∀ ω ∈ stream, ∀ t ∈ Icc tc (H : ℝ),
      physicalReadState visible ((R ω).realPath t) ∈ readDomain ∧
      physicalReadState hidden ((R ω).realPath t) ∈ readDomain ∧
      (⟨(mindActivity ((R ω).realPath t).val hidden,
        mindValue ((R ω).realPath t).val visible),((R ω).realPath t).property.1 hidden⟩ :
          NativeReadState n T) ∈ readDomain)
    (h_read_activity : ∀ x y : ℝ≥0, y ≤ x → ∀ bank : Fin n → T → ℝ,
      (⟨((x : ℝ),bank),x.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      (⟨((y : ℝ),bank),y.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      ell*((x : ℝ)-y) ≤ E.mind.reads.output ⟨((x : ℝ),bank),x.coe_nonneg⟩-
        E.mind.reads.output ⟨((y : ℝ),bank),y.coe_nonneg⟩)
    (h_read_value : ∀ x : ℝ≥0, ∀ b c : Fin n → T → ℝ,
      (⟨((x : ℝ),b),x.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      (⟨((x : ℝ),c),x.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      |E.mind.reads.output ⟨((x : ℝ),b),x.coe_nonneg⟩-
        E.mind.reads.output ⟨((x : ℝ),c),x.coe_nonneg⟩| ≤ Lv*‖b-c‖)
    (h_support_before : tc ≤ Ls)
    (h_pay : ∀ ω ∈ stream,
      let paid := -dc ω*Real.exp (-E.mind.drift.activity.ν*(Ls-tc))+
        E.mind.drift.activity.ν*(∫ s in tc..Ls,
          Real.exp (-E.mind.drift.activity.ν*(Ls-s))*zeta ω s)
      0 < paid ∧ 0 < ell*paid-Lv*‖mindValue ((R ω).realPath Ls).val visible-
        mindValue ((R ω).realPath Ls).val hidden‖) :
    let support := fun ω t ↦ -dc ω*Real.exp (-E.mind.drift.activity.ν*(t-tc))+
      E.mind.drift.activity.ν*(∫ s in tc..t, Real.exp (-E.mind.drift.activity.ν*(t-s))*zeta ω s)
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (E.supportHistory ω).W train hidden cue < -w ∧
        (E.supportHistory ω).W train hidden cue < 0 ∧
        (∀ t ∈ Icc tc (H : ℝ), support ω t ≤
          mindActivity ((R ω).realPath t).val visible-mindActivity ((R ω).realPath t).val hidden ∧
          (0 ≤ support ω t →
            ell*support ω t-Lv*‖mindValue ((R ω).realPath t).val visible-
              mindValue ((R ω).realPath t).val hidden‖ ≤
            E.mind.reads.output (physicalReadState visible ((R ω).realPath t))-
              E.mind.reads.output (physicalReadState hidden ((R ω).realPath t)))) ∧
        (0 < support ω Ls ∧ 0 <
          E.mind.reads.output (physicalReadState visible ((R ω).realPath Ls))-
            E.mind.reads.output (physicalReadState hidden ((R ω).realPath Ls))) ∧
        ∃ tg ∈ Icc Lg Ug, ∃ ts ∈ Icc Ls Us,
          E.supportRecord H false 0 ω = (tg,Sum.inl gaze) ∧
          train ≤ tg ∧
          ((E.supportHistory ω).native H false).release 1 = tg+E.mind.pause false ∧
          E.supportRecord H false 1 ω = (ts,Sum.inl select) ∧
          ∀ s, ((E.supportHistory ω).native H false).release 1 ≤ s → s < ts →
            ∀ j, (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath s) j < 0 := by
  dsimp only
  obtain ⟨good,hm,hs,hp,hg⟩ := perspective_native_sequence E H hH R stream allowance loading mismatch
    h_allowance h_stream h_mass h_start h_d0 h_L h_delta h_mismatch h_budget h_drift h_loading h_clearance
    gaze select h_windows gaze_before gaze_qualifies gaze_dominates
    select_before select_qualifies select_dominates
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ?_⟩
  have h_acquired := perspective_inhibitory_acquisition E ω hidden cue (mu ω) h_train.1 hw
    (h_mu ω (hs hω)) (h_overprediction ω (hs hω))
    (fun s hst ↦ ((hg ω hω).2.1 s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr (hst.2.trans h_train.2)) (.inl (hidden,cue))).le)
    (h_training ω (hs hω))
  have hb : ∀ t ∈ Icc tc (H : ℝ),
      (-dc ω*Real.exp (-E.mind.drift.activity.ν*(t-tc))+
        E.mind.drift.activity.ν*(∫ s in tc..t, Real.exp (-E.mind.drift.activity.ν*(t-s))*zeta ω s)) ≤
          mindActivity ((R ω).realPath t).val visible-mindActivity ((R ω).realPath t).val hidden ∧
      (0 ≤ -dc ω*Real.exp (-E.mind.drift.activity.ν*(t-tc))+
        E.mind.drift.activity.ν*(∫ s in tc..t, Real.exp (-E.mind.drift.activity.ν*(t-s))*zeta ω s) →
        ell*(-dc ω*Real.exp (-E.mind.drift.activity.ν*(t-tc))+
          E.mind.drift.activity.ν*(∫ s in tc..t, Real.exp (-E.mind.drift.activity.ν*(t-s))*zeta ω s))-
          Lv*‖mindValue ((R ω).realPath t).val visible-mindValue ((R ω).realPath t).val hidden‖ ≤
          E.mind.reads.output (physicalReadState visible ((R ω).realPath t))-
            E.mind.reads.output (physicalReadState hidden ((R ω).realPath t))) := by
    intro t ht
    have hz := (h_zeta ω (hs hω)).mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le h_tc.2]
      exact Icc_subset_Icc le_rfl ht.2)
    have ha := perspective_accumulated_support (R ω) hidden visible (zeta ω)
      h_tc.1 ht.1 ht.2 (h_enter ω (hs hω)) hz
      (fun s hst ↦ by
        have hc := h_support_coefficients ω (hs hω) s ⟨hst.1,hst.2.trans ht.2⟩
        exact perspective_support_all_branches E.mind.drift
          ((R ω).input s) ((R ω).mode s) ((R ω).realPath s).val hidden visible
          (zeta ω s) hc)
    refine ⟨ha,fun hnonneg ↦ ?_⟩
    exact perspective_score_support E.mind.reads.output ell Lv _
      (physicalReadState visible ((R ω).realPath t)) (physicalReadState hidden ((R ω).realPath t))
      readDomain (h_read_domain ω (hs hω) t ht).1
      (h_read_domain ω (hs hω) t ht).2.1 (h_read_domain ω (hs hω) t ht).2.2
      h_ell hnonneg ha h_read_activity h_read_value
  refine ⟨h_acquired.1,h_acquired.2,hb,?_,?_⟩
  · have hp := h_pay ω (hs hω)
    exact ⟨hp.1,hp.2.trans_le ((hb Ls ⟨h_support_before,h_windows.2.2.2.1.trans h_windows.2.2.2.2⟩).2 hp.1.le)⟩
  · obtain ⟨tg,htg,ts,hts,hrg,hrelease,hrs⟩ := (hg ω hω).2.2
    refine ⟨tg,htg,ts,hts,hrg,h_training_before.trans htg.1,hrelease,hrs,?_⟩
    have he := (E.support_record_event_iff H false 1 ω ts select).mp hrs
    exact ((E.supportHistory ω).native H false).search 1 |>.earliest ts select he


/-- CD20.1.5 on an arbitrary later phase. The phase target is constant
only in the affine reference. All native coefficients keep their realized
histories; the noise is incremented from the actual phase start. -/
theorem separatingPractice_phase_error
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (b : Fin N → ℝ) (ell : ℝ) {t0 t noise : ℝ} (h0 : 0 ≤ t0) (ht : 0 ≤ t)
    (h_noise : ∀ s ∈ Icc 0 t, |ProjectedHistory.noise (E.supportHistory ω) i b (t0+s)-
      ProjectedHistory.noise (E.supportHistory ω) i b t0| ≤ noise) :
    let G := E.supportHistory ω
    let mu := fun s ↦ ProjectedHistory.loss G i (t0+s)
    let remainder := fun s ↦ ProjectedHistory.forcing G i b (t0+s)-mu s*ell
    |ProjectedHistory.row G i b (t0+t)-
      (ell+(ProjectedHistory.row G i b t0-ell)*doseRetention mu t)| ≤
        forcingBill mu remainder t+2*noise := by
  dsimp only
  let G := E.supportHistory ω
  let mu := fun s ↦ ProjectedHistory.loss G i (t0+s)
  let F := fun s ↦ ProjectedHistory.forcing G i b (t0+s)
  let xi := fun s ↦ ProjectedHistory.noise G i b (t0+s)-ProjectedHistory.noise G i b t0
  have shiftInt (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 (t0+t)) :
      IntervalIntegrable (fun s ↦ f (t0+s)) volume 0 t := by
    have hsub : IntervalIntegrable f volume t0 (t0+t) := hf.mono_set (by
      rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (add_nonneg h0 ht)]
      exact Icc_subset_Icc h0 le_rfl)
    simpa only [sub_self,add_sub_cancel_left] using hsub.comp_add_left t0
  have hm : IntervalIntegrable mu volume 0 t :=
    shiftInt _ (ProjectedHistory.loss_integrable G i (add_nonneg h0 ht))
  have hf : IntervalIntegrable F volume 0 t :=
    shiftInt _ (ProjectedHistory.forcing_integrable G i b (add_nonneg h0 ht))
  have hsplit : (∫ s in (0 : ℝ)..t,doseKernel mu t s*(F s-mu s*ell)) =
      (∫ s in (0 : ℝ)..t,doseKernel mu t s*F s)-ell*(1-doseRetention mu t) := by
    have hi := (hf.continuousOn_mul (doseKernel_continuousOn hm))
    have hj := (doseKernel_loss_integrable hm).mul_const ell
    rw [show (fun s ↦ doseKernel mu t s*(F s-mu s*ell)) =
      (fun s ↦ doseKernel mu t s*F s-(doseKernel mu t s*mu s)*ell) by funext s; ring,
      intervalIntegral.integral_sub hi hj,intervalIntegral.integral_mul_const,
      doseKernel_loss_mass hm,mul_comm (1-doseRetention mu t) ell]
  have he := ProjectedHistory.exposure_history_between G i b h0 ht
  have hid : ProjectedHistory.row G i b (t0+t)-
      (ell+(ProjectedHistory.row G i b t0-ell)*doseRetention mu t) =
      doseRetention mu t*(0 : ℝ)+(∫ s in (0 : ℝ)..t,doseKernel mu t s*(F s-mu s*ell))+
        (xi t-∫ s in (0 : ℝ)..t,doseKernel mu t s*mu s*xi s) := by
    rw [hsplit]
    change ProjectedHistory.row G i b (t0+t) = _ at he
    rw [he]
    ring
  have hxic : Continuous xi := ((ProjectedHistory.noise_continuous G i b).comp
    (continuous_const.add continuous_id)).sub continuous_const
  have hb := damped_vector_bound (ξ := xi) ht hm
    (fun s _ ↦ ProjectedHistory.own_loss_nonneg E ω i (t0+s))
    hxic.continuousOn
    (by simpa only [Real.norm_eq_abs] using h_noise)
    (by simpa only [smul_eq_mul,mul_assoc] using hid)
  simpa only [Real.norm_eq_abs,abs_zero,mul_zero,zero_add] using hb

/-- Equal positive joint and separation amounts have different reference
outcomes when their timing is exchanged. This is exactly the two native
binding flows already identified above, with the full remainders paid by
phase_error on each real phase. -/
theorem separatingPractice_timing (D F z : ℝ) (hD : 0 < D) (hF : 0 < F) :
    bindingCycle D F z < 1-(1-z*Real.exp (-F))*Real.exp (-D) ∧
      (1-(1-z*Real.exp (-F))*Real.exp (-D))-bindingCycle D F z =
        (1-Real.exp (-D))*(1-Real.exp (-F)) := by
  have h1 : 0 < 1-Real.exp (-D) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2 : 0 < 1-Real.exp (-F) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have he : (1-(1-z*Real.exp (-F))*Real.exp (-D))-bindingCycle D F z =
      (1-Real.exp (-D))*(1-Real.exp (-F)) := by unfold bindingCycle; ring
  exact ⟨sub_pos.mp (he ▸ mul_pos h1 h2),he⟩

/-- 23.16's substantive maintenance statement. P: every own-noise experiment,
fixed complete row projection and its nominated zero/one practice phases.
E: hH,h_ell,h_noise,h_signed and h_margin are the complete phase-domain,
integrability, cumulative innovation, SIGNED remainder and finite ceiling
margins; hD,hF name the positive joint/separating reference doses.
Every actual coordinate stays below the ceiling, with both native writers
retained. Exchanging the same two amounts changes the reference by the
strictly positive printed timing difference. No recognition read is inferred. -/
theorem separatingPractice_preservation
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (b : Fin N → ℝ) (ell bill : ℝ → ℝ)
    {H noise ceiling D F z : ℝ} (hH : 0 ≤ H) (hD : 0 < D) (hF : 0 < F)
    (h_ell : IntervalIntegrable (fun s ↦ ProjectedHistory.loss (E.supportHistory ω) i s*ell s) volume 0 H)
    (h_noise : ∀ s ∈ Icc 0 H, |ProjectedHistory.noise (E.supportHistory ω) i b s| ≤ noise)
    (h_signed : ∀ t ∈ Icc 0 H,
      (∫ s in (0 : ℝ)..t,doseKernel (ProjectedHistory.loss (E.supportHistory ω) i) t s*
        (ProjectedHistory.forcing (E.supportHistory ω) i b s-
          ProjectedHistory.loss (E.supportHistory ω) i s*ell s)) ≤ bill t)
    (h_margin : ∀ t ∈ Icc 0 H,
      doseRetention (ProjectedHistory.loss (E.supportHistory ω) i) t*
          ProjectedHistory.row (E.supportHistory ω) i b 0+
        (∫ s in (0 : ℝ)..t,doseKernel (ProjectedHistory.loss (E.supportHistory ω) i) t s*
          ProjectedHistory.loss (E.supportHistory ω) i s*ell s)+bill t+2*noise < ceiling) :
    (∀ t ∈ Icc 0 H, ProjectedHistory.row (E.supportHistory ω) i b t < ceiling) ∧
    bindingCycle D F z < 1-(1-z*Real.exp (-F))*Real.exp (-D) ∧
    (1-(1-z*Real.exp (-F))*Real.exp (-D))-bindingCycle D F z =
      (1-Real.exp (-D))*(1-Real.exp (-F)) := by
  refine ⟨?_,separatingPractice_timing D F z hD hF⟩
  intro t ht
  let G := E.supportHistory ω
  let loss := ProjectedHistory.loss G i
  let xi := ProjectedHistory.noise G i b
  have hm := ProjectedHistory.loss_integrable G i ht.1
  have hf := ProjectedHistory.forcing_integrable G i b ht.1
  have hell := h_ell.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hH]; exact Icc_subset_Icc le_rfl ht.2)
  have hs : (∫ s in (0 : ℝ)..t,doseKernel loss t s*
      (ProjectedHistory.forcing G i b s-loss s*ell s)) =
      (∫ s in (0 : ℝ)..t,doseKernel loss t s*ProjectedHistory.forcing G i b s)-
        (∫ s in (0 : ℝ)..t,doseKernel loss t s*loss s*ell s) := by
    simpa only [mul_sub,mul_assoc] using intervalIntegral.integral_sub
      (hf.continuousOn_mul (doseKernel_continuousOn hm))
      (hell.continuousOn_mul (doseKernel_continuousOn hm))
  have hn := damped_noise_bound ht.1 hm (fun s _ ↦ ProjectedHistory.own_loss_nonneg E ω i s)
    (ProjectedHistory.noise_continuous G i b).continuousOn
    (by simpa only [Real.norm_eq_abs] using fun s hs ↦ h_noise s ⟨hs.1,hs.2.trans ht.2⟩)
  have hn0 : 0 ≤ noise := (abs_nonneg _).trans (h_noise 0 ⟨le_rfl,hH⟩)
  change |xi t-∫ s in (0 : ℝ)..t,doseKernel loss t s*loss s*xi s| ≤
    (2-doseRetention loss t)*noise at hn
  have hret : 0 ≤ doseRetention loss t := (Real.exp_pos _).le
  have hn' : xi t-∫ s in (0 : ℝ)..t,doseKernel loss t s*loss s*xi s ≤ 2*noise :=
    (abs_le.mp hn).2.trans (by nlinarith)
  have he := ProjectedHistory.exposure_history_kernel G i b ht.1
  change ProjectedHistory.row G i b t =
    doseRetention loss t*ProjectedHistory.row G i b 0+
      (∫ s in (0 : ℝ)..t,doseKernel loss t s*ProjectedHistory.forcing G i b s)+
      (xi t-∫ s in (0 : ℝ)..t,doseKernel loss t s*loss s*xi s) at he
  have hb := h_signed t ht
  have hc := h_margin t ht
  linarith only [he,hs,hn',hb,hc]

/-- The receiver exposure test with the complete reference-error bill.
P: E,omega,i,b,ell select the existing full row and binding reference.
E: ht,h_noise are its finite interval and projected innovation allowance.
The exact native writer identity, the forcing/innovation error and every
positive fraction's unweighted exposure iff hold together; neither writer
is deleted from the native path when its homogeneous factor is tested. -/
theorem separatingPractice_complete_exposure
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (b : Fin N → ℝ) (ell : ℝ) {t noise : ℝ} (ht : 0 ≤ t)
    (h_noise : ∀ s ∈ Icc 0 t, |ProjectedHistory.noise (E.supportHistory ω) i b s| ≤ noise) :
    let G := E.supportHistory ω
    let loss := ProjectedHistory.loss G i
    let forcing := ProjectedHistory.forcing G i b
    let xi := ProjectedHistory.noise G i b
    ProjectedHistory.row G i b t = doseRetention loss t*ProjectedHistory.row G i b 0+
      (∫ s in (0 : ℝ)..t,doseKernel loss t s*forcing s)+
      (xi t-∫ s in (0 : ℝ)..t,doseKernel loss t s*loss s*xi s) ∧
    |ProjectedHistory.row G i b t-(ell+(ProjectedHistory.row G i b 0-ell)*doseRetention loss t)| ≤
      forcingBill loss (fun s ↦ forcing s-loss s*ell) t+2*noise ∧
    ∀ z : ℝ, 0 < z →
      (z ≤ doseRetention loss t ↔
        (∫ s in (0 : ℝ)..t,G.gain s*G.x s i) ≤ -Real.log z/E.mind.β) := by
  dsimp only
  let G := E.supportHistory ω
  have hn0 : ProjectedHistory.noise G i b 0 = 0 := by
    simp only [ProjectedHistory.noise,Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  have hb := separatingPractice_phase_error E ω i b ell (t0 := 0) (noise := noise) le_rfl ht (by
    intro s hs
    simpa only [zero_add,show ProjectedHistory.noise (E.supportHistory ω) i b 0 = 0 from hn0,
      sub_zero] using h_noise s hs)
  refine ⟨ProjectedHistory.exposure_history_kernel G i b ht,?_,?_⟩
  · simpa only [zero_add] using hb
  · intro z hz
    exact separatingPractice_receiver_exposure E ω i t z hz

end
end MindFormal

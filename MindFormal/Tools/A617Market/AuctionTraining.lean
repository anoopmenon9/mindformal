import MindFormal.Tools.A617Market.AuctionPractice

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section

/-- The two-cue version of MN1 (M1), with its complete shared forecast
matrix A²[J+G(I-J)]/2. F and G are the already filtered reset coefficients;
they are not independently fitted quote-value updates. -/
def averagedIII (eta A F G tau : ℝ) (U z : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  eta*A/2*((U 0+U 1)/2+F*(U i-(U 0+U 1)/2))-
    eta*A^2/(2*tau)*((z 0+z 1)/2+G*(z i-(z 0+z 1)/2))

def contrastRate (eta A G tau : ℝ) : ℝ := eta*A^2*G/(2*tau)
def contrastTarget (A F G tau : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  tau/A*(F/G)*(U 0-U 1)

theorem averagedIII_contrast (eta A F G tau : ℝ) (U z : Fin 2 → ℝ)
    (hA : A≠0) (hG : G≠0) (ht : tau≠0) :
    averagedIII eta A F G tau U z 0-averagedIII eta A F G tau U z 1=
      contrastRate eta A G tau*(contrastTarget A F G tau U-(z 0-z 1)) := by
  unfold averagedIII contrastRate contrastTarget
  field_simp
  ring

/-- Both eigenmodes of the full averaged two-cue system, from any incoming
bank. In particular the contrast retention is derived from III's matrix. -/
def trainingValues (eta A F G tau : ℝ) (U z : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) : ℝ :=
  tau/A*(U 0+U 1)/2+
    Real.exp (-(eta*A^2/(2*tau))*t)*((z 0+z 1)/2-tau/A*(U 0+U 1)/2)+
    (if i=0 then 1 else -1)*
      (contrastTarget A F G tau U+
        Real.exp (-contrastRate eta A G tau*t)*((z 0-z 1)-contrastTarget A F G tau U))/2

theorem trainingValues_zero (eta A F G tau : ℝ) (U z : Fin 2 → ℝ) :
    trainingValues eta A F G tau U z 0=z := by
  funext i
  fin_cases i <;> norm_num [trainingValues] <;> ring

theorem trainingValues_III (eta A F G tau : ℝ) (U z : Fin 2 → ℝ)
    (hA : A≠0) (hG : G≠0) (ht : tau≠0) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ trainingValues eta A F G tau U z s i)
      (averagedIII eta A F G tau U (trainingValues eta A F G tau U z t) i) t := by
  have hp := ((hasDerivAt_id t).const_mul (-(eta*A^2/(2*tau)))).exp
  have hn := ((hasDerivAt_id t).const_mul (-contrastRate eta A G tau)).exp
  have hd := ((hp.mul_const ((z 0+z 1)/2-tau/A*(U 0+U 1)/2)).const_add
    (tau/A*(U 0+U 1)/2)).add
      ((((hn.mul_const ((z 0-z 1)-contrastTarget A F G tau U)).const_add
        (contrastTarget A F G tau U)).const_mul (if i=0 then 1 else -1)).div_const 2)
  convert hd using 1
  · rfl
  · unfold averagedIII trainingValues contrastRate contrastTarget
    fin_cases i <;> norm_num [id_eq]
    all_goals field_simp; ring

theorem trainingValues_contrast (eta A F G tau : ℝ) (U z : Fin 2 → ℝ) (t : ℝ) :
    trainingValues eta A F G tau U z t 0-trainingValues eta A F G tau U z t 1=
      Real.exp (-contrastRate eta A G tau*t)*(z 0-z 1)+
        (1-Real.exp (-contrastRate eta A G tau*t))*contrastTarget A F G tau U := by
  norm_num [trainingValues]
  ring

theorem contrast_retention {eta A G tau H : ℝ} (he : 0<eta) (hA : 0<A)
    (hG : 0<G) (ht : 0<tau) (hH : 0<H) :
    0<Real.exp (-contrastRate eta A G tau*H) ∧
      Real.exp (-contrastRate eta A G tau*H)<1 := by
  refine ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr ?_⟩
  have hr : 0<contrastRate eta A G tau := by
    unfold contrastRate
    positivity
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- A full averaged-III block followed by its Gaussian blank increment
gives the recurrence used in IM1.2, with the actual previous bank retained. -/
theorem practice_from_III (eta A F G tau H : ℝ) (U : Fin 2 → ℝ)
    (Z : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    let e := Real.exp (-contrastRate eta A G tau*H)
    let target := contrastTarget A F G tau U
    let z : Fin 2 → ℝ := fun i ↦ if i=0 then practice e target Z m ω else 0
    practice e target Z (m+1) ω=
      trainingValues eta A F G tau U z H 0-trainingValues eta A F G tau U z H 1+Z m ω := by
  dsimp only
  rw [trainingValues_contrast,practice_recurrence]
  norm_num

omit [MeasurableSpace Ω] in
/-- A realized scalar averaged-training comparison. The fixed coefficients
F=1/4 and G=3/8 are MN1's reset filters at lambda=nu=a=1. Both value
coordinates solve the full matrix writer, and each block retains its
incoming bank before adding its specified blank innovation. -/
def AveragedPractice (cv e : ℝ) (U : Fin 2 → ℝ) (Z : ℕ → Ω → ℝ) : Prop :=
  ∃ eta tau : ℝ,0<eta ∧ 0<tau ∧
    contrastTarget (1/2) (1/4) (3/8) tau U=cv*(U 0-U 1) ∧
    Real.exp (-contrastRate eta (1/2) (3/8) tau)=e ∧
    (∀ z t i,HasDerivAt (fun s ↦ trainingValues eta (1/2) (1/4) (3/8) tau U z s i)
      (averagedIII eta (1/2) (1/4) (3/8) tau U
        (trainingValues eta (1/2) (1/4) (3/8) tau U z t) i) t) ∧
    (∀ m ω,
      let z : Fin 2 → ℝ := fun i ↦ if i=0 then practice e (cv*(U 0-U 1)) Z m ω else 0
      practice e (cv*(U 0-U 1)) Z (m+1) ω=
        trainingValues eta (1/2) (1/4) (3/8) tau U z 1 0-
          trainingValues eta (1/2) (1/4) (3/8) tau U z 1 1+Z m ω)

omit [MeasurableSpace Ω] in
theorem averagedPractice_exists {cv e : ℝ} (hcv : 0<cv) (he : 0<e) (he1 : e<1)
    (U : Fin 2 → ℝ) (Z : ℕ → Ω → ℝ) : AveragedPractice cv e U Z := by
  let eta := 16*cv*(-Real.log e)
  let tau := 3*cv/4
  have hlog := Real.log_neg he he1
  have heta : 0<eta := mul_pos (mul_pos (by norm_num : (0:ℝ)<16) hcv) (neg_pos.mpr hlog)
  have htau : 0<tau := by dsimp [tau]; positivity
  have hc : cv≠0 := hcv.ne'
  have htarget : contrastTarget (1/2) (1/4) (3/8) tau U=cv*(U 0-U 1) := by
    unfold contrastTarget
    dsimp [tau]
    ring
  have hrate : contrastRate eta (1/2) (3/8) tau= -Real.log e := by
    unfold contrastRate
    dsimp [eta,tau]
    field_simp
    ring
  have hret : Real.exp (-contrastRate eta (1/2) (3/8) tau)=e := by
    rw [hrate,neg_neg,Real.exp_log he]
  refine ⟨eta,tau,heta,htau,htarget,hret,?_,?_⟩
  · intro z t i
    exact trainingValues_III eta (1/2) (1/4) (3/8) tau U z
      (by norm_num) (by norm_num) htau.ne' t i
  · intro m ω
    have h := practice_from_III eta (1/2) (1/4) (3/8) tau 1 U Z m ω
    simpa only [mul_one,hret,htarget] using h

end
end MindFormal.A617Market.Auction

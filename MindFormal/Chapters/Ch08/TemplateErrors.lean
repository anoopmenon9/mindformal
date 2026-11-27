import MindFormal.Chapters.Ch08.RepeatedContexts
import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Tools.ExponentialDose
import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-! P11's error bill across all held-template transitions. The comparison
uses the existing continuing reference and native corridor. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators

set_option maxHeartbeats 2000000 in
-- Vector norm differentiation and the integrated comparison require additional elaboration.
/-- Integral energy Grönwall with variable coefficient. Absolute continuity
allows every finite template transition; no derivative at a switch is needed. -/
theorem template_energy_gronwall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : ℝ → E} {d f : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (he : AbsolutelyContinuousOnInterval e 0 H)
    (hed : ∀ᵐ t,t ∈ Ioo 0 H → DifferentiableAt ℝ e t)
    (hd : IntervalIntegrable d volume 0 H) (hf : IntervalIntegrable f volume 0 H)
    (hd0 : ∀ t ∈ Icc 0 H,0 ≤ d t) (hf0 : ∀ t ∈ Icc 0 H,0 ≤ f t)
    (energy : ∀ᵐ t, t ∈ Ioo 0 H →
      inner ℝ (e t) (deriv e t) ≤ d t*‖e t‖^2+f t*‖e t‖) :
    ∀ t ∈ Icc 0 H,‖e t‖ ≤ (‖e 0‖+∫ s in (0:ℝ)..t,f s)*
      Real.exp (∫ s in (0:ℝ)..t,d s) := by
  let r := doseRetention d
  let φ := fun t ↦ ‖e t‖
  have hφ : AbsolutelyContinuousOnInterval φ 0 H :=
    (lipschitzWith_one_norm : LipschitzWith 1 (norm : E → ℝ)).comp_absolutelyContinuousOnInterval he
  have hr : AbsolutelyContinuousOnInterval r 0 H := doseRetention_ac hd
  have hQ : AbsolutelyContinuousOnInterval (fun s ↦ r s*φ s) 0 H := hr.fun_mul hφ
  intro t ht
  have hsub : uIcc (0:ℝ) t ⊆ uIcc (0:ℝ) H := by
    rw [uIcc_of_le ht.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl ht.2
  have hftc := (hQ.mono hsub).integral_deriv_eq_sub
  have hderiv : ∀ᵐ s, s ∈ Ioo (0:ℝ) t →
      deriv (fun s ↦ r s*φ s) s ≤ f s := by
    filter_upwards [hed,hφ.ae_differentiableAt,
      hd.ae_hasDerivAt_integral,energy] with s hes hps hds hen hs
    have hsH : s ∈ Icc (0:ℝ) H := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    have hsu : s ∈ uIcc (0:ℝ) H := by rwa [uIcc_of_le hH]
    have hφd : deriv φ s ≤ d s*φ s+f s := by
      by_cases hz : e s=0
      · have hm : IsLocalMin φ s := Filter.Eventually.of_forall fun y ↦ by
          dsimp [φ]
          rw [hz,norm_zero]
          exact norm_nonneg _
        rw [hm.deriv_eq_zero]
        dsimp [φ]
        rw [hz,norm_zero,mul_zero,zero_add]
        exact hf0 s hsH
      · have hnorm : 0<‖e s‖ := norm_pos_iff.mpr hz
        have h1 := (hes ⟨hs.1,lt_of_lt_of_le hs.2 ht.2⟩).hasDerivAt.norm_sq
        have h2 := (hps hsu).hasDerivAt.pow 2
        have hEq := h1.unique h2
        have hEn := hen ⟨hs.1,lt_of_lt_of_le hs.2 ht.2⟩
        dsimp [φ] at hEq ⊢
        norm_num only [Nat.cast_ofNat,pow_one] at hEq
        apply (mul_le_mul_iff_right₀ hnorm).mp
        nlinarith only [hEn,hEq]
    have hrD := ((hds hsu 0 left_mem_uIcc).neg).exp
    change HasDerivAt r (Real.exp (-(∫ y in (0:ℝ)..s,d y)) * -d s) s at hrD
    change deriv (r*φ) s ≤ f s
    rw [(hrD.mul (hps hsu).hasDerivAt).deriv]
    have hr0 : 0<r s := Real.exp_pos _
    have hr1 : r s ≤ 1 := doseRetention_le_one hsH.1
      (fun y hy ↦ hd0 y ⟨hy.1,hy.2.trans hsH.2⟩)
    have hh := mul_le_mul_of_nonneg_left hφd hr0.le
    have hhf := mul_le_mul_of_nonneg_right hr1 (hf0 s hsH)
    change r s * -d s*φ s+r s*deriv φ s ≤ f s
    nlinarith only [hh,hhf]
  have hne0 : ∀ᵐ s ∂(volume : Measure ℝ),s≠0 := by rw [ae_iff]; simp
  have hnet : ∀ᵐ s ∂(volume : Measure ℝ),s≠t := by rw [ae_iff]; simp
  have hint := intervalIntegral.integral_mono_ae_restrict ht.1
    (hQ.mono hsub).intervalIntegrable_deriv (hf.mono_set hsub)
    (by
      change ∀ᵐ s ∂volume.restrict (Icc 0 t),deriv (fun s ↦ r s*φ s) s ≤ f s
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hderiv,hne0,hnet] with s hs hs0 hst hsI
      exact hs ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0),lt_of_le_of_ne hsI.2 hst⟩)
  rw [hftc] at hint
  have hrzero : r 0=1 := by simp [r,doseRetention]
  rw [hrzero,one_mul] at hint
  have hh := mul_le_mul_of_nonneg_right hint (Real.exp_pos (∫ s in (0:ℝ)..t,d s)).le
  have hrinv : r t*Real.exp (∫ s in (0:ℝ)..t,d s)=1 := by
    dsimp [r,doseRetention]
    rw [← Real.exp_add]
    simp
  dsimp [φ] at hh ⊢
  have heq : (r t*‖e t‖-‖e 0‖)*Real.exp (∫ s in (0:ℝ)..t,d s)=
      ‖e t‖-‖e 0‖*Real.exp (∫ s in (0:ℝ)..t,d s) := by
    calc
      _ = ‖e t‖*(r t*Real.exp (∫ s in (0:ℝ)..t,d s))-
          ‖e 0‖*Real.exp (∫ s in (0:ℝ)..t,d s) := by ring
      _ = _ := by rw [hrinv,mul_one]
  rw [heq] at hh
  linarith only [hh]

/-- Rank-one coefficient differences are bounded before applying them to
any bank. This keeps complete vector correlations in the P11 calculation. -/
theorem template_rank_defect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C F v : E) :
    ‖(inner ℝ C v) • C-(inner ℝ F v) • F‖ ≤ (‖C‖+‖F‖)*‖C-F‖*‖v‖ := by
  have hid : (inner ℝ C v) • C-(inner ℝ F v) • F=
      (inner ℝ C v) • (C-F)+(inner ℝ (C-F) v) • F := by
    simp only [inner_sub_left,sub_smul,smul_sub]
    abel
  rw [hid]
  calc
    _ ≤ ‖(inner ℝ C v) • (C-F)‖+‖(inner ℝ (C-F) v) • F‖ := norm_add_le _ _
    _ = |inner ℝ C v| *‖C-F‖+|inner ℝ (C-F) v| *‖F‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ (‖C‖*‖v‖)*‖C-F‖+(‖C-F‖*‖v‖)*‖F‖ := add_le_add
      (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
-- Expanding the complete writer produces several finite vector norm estimates.
/-- P11's coefficient and delivery defects from the two complete writers.
The reference bank on the right continues to learn. -/
theorem template_writer_defect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C D F v u : E) {eta tau K L : ℝ} (he : 0 ≤ eta) (ht : 0<tau) :
    let d := eta*(‖C‖*‖D‖+(‖C‖+‖F‖)*‖C-F‖/tau)
    let forcing := eta*|L| *‖C-F‖+eta*|K-L| *‖C‖
    let r := (eta*(K+inner ℝ D v-inner ℝ C v/tau)) • C-
      (eta*(L-inner ℝ F u/tau)) • F+(eta/tau*inner ℝ F (v-u)) • F
    ‖r‖ ≤ d*‖v‖+forcing := by
  intro d forcing r
  have hid : r=
      eta • ((inner ℝ D v) • C)-
      (eta/tau) • ((inner ℝ C v) • C-(inner ℝ F v) • F)+
      (eta*L) • (C-F)+(eta*(K-L)) • C := by
    dsimp [r]
    simp only [inner_sub_right,smul_sub,smul_smul]
    module
  rw [hid]
  calc
    _ ≤ (‖eta • ((inner ℝ D v) • C)‖+
        ‖(eta/tau) • ((inner ℝ C v) • C-(inner ℝ F v) • F)‖)+
        ‖(eta*L) • (C-F)‖+‖(eta*(K-L)) • C‖ := by
      calc
        _ ≤ ‖eta • ((inner ℝ D v) • C)-
            (eta/tau) • ((inner ℝ C v) • C-(inner ℝ F v) • F)+
            (eta*L) • (C-F)‖+‖(eta*(K-L)) • C‖ := norm_add_le _ _
        _ ≤ (‖eta • ((inner ℝ D v) • C)-
            (eta/tau) • ((inner ℝ C v) • C-(inner ℝ F v) • F)‖+
            ‖(eta*L) • (C-F)‖)+‖(eta*(K-L)) • C‖ := by
          gcongr
          exact norm_add_le _ _
        _ ≤ _ := by
          gcongr
          exact norm_sub_le _ _
    _ = eta*(|inner ℝ D v| *‖C‖)+(eta/tau)*
        ‖(inner ℝ C v) • C-(inner ℝ F v) • F‖+
        eta*|L| *‖C-F‖+eta*|K-L| *‖C‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg he,
        abs_div,abs_of_pos ht]
    _ ≤ eta*((‖D‖*‖v‖)*‖C‖)+(eta/tau)*((‖C‖+‖F‖)*‖C-F‖*‖v‖)+
        eta*|L| *‖C-F‖+eta*|K-L| *‖C‖ := by
      gcongr
      · exact abs_real_inner_le_norm _ _
      · exact template_rank_defect C F v
    _ = _ := by dsimp [d,forcing]; ring


set_option maxHeartbeats 2000000 in
-- Vector norm differentiation and the integrated comparison require additional elaboration.
/-- P11 with delivery discrepancies charged. Verified AC references may
have arbitrarily many finite template transitions; the equations need hold
only almost everywhere. The complete presence derivative remains. -/
theorem complete_template_error {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v u C D F : ℝ → E) (K L : ℝ → ℝ)
    {eta tau H Vref εin : ℝ} (he : 0 ≤ eta) (ht : 0<tau) (hH : 0 ≤ H)
    (hv : AbsolutelyContinuousOnInterval v 0 H)
    (hu : AbsolutelyContinuousOnInterval u 0 H)
    (veq : ∀ᵐ t,t ∈ Ioo 0 H → HasDerivAt v
      ((eta*(K t+inner ℝ (D t) (v t)-inner ℝ (C t) (v t)/tau)) • C t) t)
    (ueq : ∀ᵐ t,t ∈ Ioo 0 H → HasDerivAt u
      ((eta*(L t-inner ℝ (F t) (u t)/tau)) • F t) t)
    (ub : ∀ t ∈ Icc 0 H,‖u t‖ ≤ Vref) (entrance : ‖v 0-u 0‖ ≤ εin)
    (hd : IntervalIntegrable
      (fun t ↦ eta*(‖C t‖*‖D t‖+(‖C t‖+‖F t‖)*‖C t-F t‖/tau)) volume 0 H)
    (hf : IntervalIntegrable
      (fun t ↦ eta*|L t| *‖C t-F t‖+eta*|K t-L t| *‖C t‖) volume 0 H) :
    let d := fun t ↦ eta*(‖C t‖*‖D t‖+(‖C t‖+‖F t‖)*‖C t-F t‖/tau)
    let f := fun t ↦ eta*|L t| *‖C t-F t‖+eta*|K t-L t| *‖C t‖
    ∀ t ∈ Icc 0 H,‖v t-u t‖ ≤
      (εin+Vref*(∫ s in (0:ℝ)..H,d s)+(∫ s in (0:ℝ)..H,f s))*
        Real.exp (∫ s in (0:ℝ)..H,d s) := by
  intro d f
  let e := fun t ↦ v t-u t
  let g := fun t ↦ Vref*d t+f t
  have hV : 0 ≤ Vref := (norm_nonneg _).trans (ub 0 ⟨le_rfl,hH⟩)
  have hd0 t : 0 ≤ d t := by dsimp [d]; positivity
  have hf0 t : 0 ≤ f t := by dsimp [f]; positivity
  have hg0 t : 0 ≤ g t := add_nonneg (mul_nonneg hV (hd0 t)) (hf0 t)
  have hgi : IntervalIntegrable g volume 0 H := (hd.const_mul Vref).add hf
  have hed : ∀ᵐ t,t ∈ Ioo 0 H → DifferentiableAt ℝ e t := by
    filter_upwards [veq,ueq] with t hvt hut htm
    exact ((hvt htm).sub (hut htm)).differentiableAt
  have henergy : ∀ᵐ t,t ∈ Ioo 0 H →
      inner ℝ (e t) (deriv e t) ≤ d t*‖e t‖^2+g t*‖e t‖ := by
    filter_upwards [veq,ueq] with t hvt hut htm
    have hvu := (hvt htm).sub (hut htm)
    change HasDerivAt e _ t at hvu
    rw [hvu.deriv]
    let vp := (eta*(K t+inner ℝ (D t) (v t)-inner ℝ (C t) (v t)/tau)) • C t
    let up := (eta*(L t-inner ℝ (F t) (u t)/tau)) • F t
    let r := vp-up+(eta/tau*inner ℝ (F t) (e t)) • F t
    have hr : ‖r‖ ≤ d t*‖v t‖+f t := template_writer_defect
      (C t) (D t) (F t) (v t) (u t) he ht
    have hdis : 0 ≤ eta/tau*(inner ℝ (F t) (e t))^2 := by positivity
    have hie : inner ℝ (e t) (vp-up)=
        inner ℝ (e t) r-eta/tau*(inner ℝ (F t) (e t))^2 := by
      dsimp [r]
      rw [inner_add_right,real_inner_smul_right,real_inner_comm (e t) (F t)]
      ring
    have hnorm : ‖v t‖ ≤ ‖e t‖+Vref := by
      calc
        _ = ‖e t+u t‖ := by dsimp [e]; rw [sub_add_cancel]
        _ ≤ ‖e t‖+‖u t‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_right (ub t ⟨htm.1.le,htm.2.le⟩) _
    change inner ℝ (e t) (vp-up) ≤ _
    calc
      _ ≤ inner ℝ (e t) r := by linarith only [hie,hdis]
      _ ≤ ‖e t‖*‖r‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖e t‖*(d t*‖v t‖+f t) := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ ≤ ‖e t‖*(d t*(‖e t‖+Vref)+f t) := by gcongr
      _ = _ := by dsimp [g]; ring
  have hb := template_energy_gronwall hH (hv.fun_sub hu) hed hd hgi
    (fun t _ ↦ hd0 t) (fun t _ ↦ hg0 t) henergy
  intro t htm
  have hsub : uIcc (0:ℝ) t ⊆ uIcc (0:ℝ) H := by
    rw [uIcc_of_le htm.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl htm.2
  have hdt : (∫ s in (0:ℝ)..t,d s) ≤ ∫ s in (0:ℝ)..H,d s :=
    intervalIntegral.integral_mono_interval le_rfl htm.1 htm.2
      (Filter.Eventually.of_forall fun s ↦ hd0 s) hd
  have hgt : (∫ s in (0:ℝ)..t,g s) ≤ ∫ s in (0:ℝ)..H,g s :=
    intervalIntegral.integral_mono_interval le_rfl htm.1 htm.2
      (Filter.Eventually.of_forall fun s ↦ hg0 s) hgi
  have hgH : (∫ s in (0:ℝ)..H,g s)=
      Vref*(∫ s in (0:ℝ)..H,d s)+(∫ s in (0:ℝ)..H,f s) := by
    rw [intervalIntegral.integral_add (hd.const_mul Vref) hf,intervalIntegral.integral_const_mul]
  calc
    _ ≤ (‖e 0‖+∫ s in (0:ℝ)..t,g s)*Real.exp (∫ s in (0:ℝ)..t,d s) := hb t htm
    _ ≤ (εin+∫ s in (0:ℝ)..H,g s)*Real.exp (∫ s in (0:ℝ)..H,d s) := by
      apply mul_le_mul (add_le_add entrance hgt) (Real.exp_le_exp.mpr hdt)
        (Real.exp_pos _).le
      exact add_nonneg ((norm_nonneg _).trans entrance)
        (intervalIntegral.integral_nonneg hH (fun s _ ↦ hg0 s))
    _ = _ := by rw [hgH]; ring


/-- The native part of VH5.8: the existing full-state corridor and a P11
reference comparison add their errors on the same own-noise event. -/
theorem native_template_coordinate {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (A : StateLearning Ω N n T Λ J) (hA : A.Contained) (hinput : A.control.εu=0)
    (b : Fin n) (a : T) (v u : Ω → ℝ → EuclideanSpace ℝ (Fin N))
    (verified : ∀ z t i,v z t i=A.run.refCoordinate z (.inr (.inr (.inl (i,b,a)))) t)
    (error : Ω → ℝ)
    (comparison : ∀ z ∈ A.run.good,∀ t ∈ Icc 0 (A.horizon:ℝ),‖v z t-u z t‖ ≤ error z) :
    MeasurableSet A.run.good ∧ 1-A.control.failure ≤ A.run.data.μ.real A.run.good ∧
    (∀ᵐ z ∂A.run.data.μ,z ∈ A.run.good → A.experiment.OnOwnNoise z A.horizon) ∧
    ∀ z ∈ A.run.good,∀ t ∈ Icc 0 (A.horizon:ℝ),∀ i,
      |A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t-u z t i| ≤
        A.run.control.error+error z := by
  have hs := A.own_tube hA hinput
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
  intro z hz t ht i
  have hnative := (hs.2.2.2 z hz t ht).2 (.inr (.inr (.inl (i,b,a))))
  have hcomponent0 : |v z t i-u z t i| ≤ ‖v z t-u z t‖ := by
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using
      PiLp.norm_apply_le (v z t-u z t) i
  have hcomponent := hcomponent0.trans (comparison z hz t ht)
  have hsum := abs_add_le
    (A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t-v z t i) (v z t i-u z t i)
  rw [verified z t i] at hsum hcomponent
  have h := hsum.trans (add_le_add hnative hcomponent)
  simpa only [sub_add_sub_cancel] using h


/-- P11's computed deterministic error, including delivery mismatch. -/
def templateErrorBudget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C D F : ℝ → E) (K L : ℝ → ℝ) (eta tau H Vref εin : ℝ) : ℝ :=
  let d := fun t ↦ eta*(‖C t‖*‖D t‖+(‖C t‖+‖F t‖)*‖C t-F t‖/tau)
  let f := fun t ↦ eta*|L t| *‖C t-F t‖+eta*|K t-L t| *‖C t‖
  (εin+Vref*(∫ s in (0:ℝ)..H,d s)+(∫ s in (0:ℝ)..H,f s))*
    Real.exp (∫ s in (0:ℝ)..H,d s)

/-- VH5.8 on every contained native learning experiment. The full-writer
reference and arbitrary template calendar are verified by their AC equations;
P11 and the native coordinate, sign, contrast and read bills are derived. -/
theorem native_template_error {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (A : StateLearning Ω N n T Λ J) (hA : A.Contained) (hinput : A.control.εu=0)
    (b : Fin n) (a : T) (v u C D F : Ω → ℝ → EuclideanSpace ℝ (Fin N))
    (K L : Ω → ℝ → ℝ) {eta tau Vref εin : ℝ} (he : 0 ≤ eta) (ht : 0<tau)
    (verified : ∀ z t i,v z t i=A.run.refCoordinate z (.inr (.inr (.inl (i,b,a)))) t)
    (hv : ∀ z ∈ A.run.good,AbsolutelyContinuousOnInterval (v z) 0 A.horizon)
    (hu : ∀ z ∈ A.run.good,AbsolutelyContinuousOnInterval (u z) 0 A.horizon)
    (veq : ∀ z ∈ A.run.good,∀ᵐ t,t ∈ Ioo 0 (A.horizon:ℝ) → HasDerivAt (v z)
      ((eta*(K z t+inner ℝ (D z t) (v z t)-inner ℝ (C z t) (v z t)/tau)) • C z t) t)
    (ueq : ∀ z ∈ A.run.good,∀ᵐ t,t ∈ Ioo 0 (A.horizon:ℝ) → HasDerivAt (u z)
      ((eta*(L z t-inner ℝ (F z t) (u z t)/tau)) • F z t) t)
    (ub : ∀ z ∈ A.run.good,∀ t ∈ Icc 0 (A.horizon:ℝ),‖u z t‖ ≤ Vref)
    (entrance : ∀ z ∈ A.run.good,‖v z 0-u z 0‖ ≤ εin)
    (hd : ∀ z ∈ A.run.good,IntervalIntegrable
      (fun t ↦ eta*(‖C z t‖*‖D z t‖+(‖C z t‖+‖F z t‖)*‖C z t-F z t‖/tau))
      volume 0 (A.horizon:ℝ))
    (hf : ∀ z ∈ A.run.good,IntervalIntegrable
      (fun t ↦ eta*|L z t| *‖C z t-F z t‖+eta*|K z t-L z t| *‖C z t‖)
      volume 0 (A.horizon:ℝ)) :
    let B := fun z ↦ A.run.control.error+
      templateErrorBudget (C z) (D z) (F z) (K z) (L z) eta tau A.horizon Vref εin
    MeasurableSet A.run.good ∧ 1-A.run.control.failure ≤ A.run.data.μ.real A.run.good ∧
    (∀ᵐ z ∂A.run.data.μ,z ∈ A.run.good → A.experiment.OnOwnNoise z A.horizon) ∧
    (∀ z ∈ A.run.good,∀ t ∈ Icc 0 (A.horizon:ℝ),
      (∀ i,|A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t-u z t i| ≤ B z) ∧
      (∀ i,(B z<u z t i → 0<A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t) ∧
        (u z t i < -B z → A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t<0)) ∧
      (∀ i j,2*B z<u z t i-u z t j →
        A.run.coordinate z (.inr (.inr (.inl (j,b,a)))) t<
          A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t) ∧
      (∀ ℓ : Fin N → ℝ,
        |(∑ i,ℓ i*A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t)-
          ∑ i,ℓ i*u z t i| ≤ (∑ i,|ℓ i|)*B z)) := by
  intro B
  have hc := native_template_coordinate A hA hinput b a v u verified
    (fun z ↦ templateErrorBudget (C z) (D z) (F z) (K z) (L z)
      eta tau A.horizon Vref εin) (by
        intro z hz
        exact complete_template_error (v z) (u z) (C z) (D z) (F z) (K z) (L z)
          he ht A.horizon.coe_nonneg (hv z hz) (hu z hz) (veq z hz) (ueq z hz)
          (ub z hz) (entrance z hz) (hd z hz) (hf z hz))
  refine ⟨hc.1,hc.2.1,hc.2.2.1,?_⟩
  intro z hz t htm
  have hh := hc.2.2.2 z hz t htm
  change ∀ i,|A.run.coordinate z (.inr (.inr (.inl (i,b,a)))) t-u z t i| ≤ B z at hh
  refine ⟨hh,fun i ↦ sign_of_margin (hh i),fun i j hgap ↦
    contrast_of_margin (hh i) (hh j) hgap,?_⟩
  intro ℓ
  exact read_of_margin ℓ _ _ hh


end
end MindFormal

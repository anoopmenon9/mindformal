import MindFormal.Tools.A695GamesRoles.RetainedCalendar
import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.RetainedCalendar
noncomputable section
open Set Filter Topology

def totalDose (epsilon : ℝ) : ℝ := 26*epsilon+3*Real.log 2

def relationPrice (epsilon : ℝ) : ℝ :=
  (4000*totalDose epsilon*epsilon^5+epsilon^11)*Real.exp (50*totalDose epsilon*epsilon^5)

def focalPrice (epsilon : ℝ) : ℝ :=
  (3000000*totalDose epsilon*epsilon^5+epsilon^11)*Real.exp (10000*totalDose epsilon*epsilon^5)

def partnerPrice (epsilon : ℝ) : ℝ :=
  (1000000*totalDose epsilon*(2*epsilon^2*totalDose epsilon+epsilon^3)+epsilon^11)*
    Real.exp (10000*totalDose epsilon)+6000*epsilon

def failurePrice (epsilon : ℝ) : ℝ := 13440*(totalDose epsilon)^4*epsilon^2

theorem dose_identity {epsilon : ℝ} (he : epsilon ≠ 0) :
    epsilon*horizon epsilon=totalDose epsilon := by
  dsimp [horizon,freeTime,period,duration,totalDose]
  field_simp
  ring

theorem price_identities {epsilon : ℝ} (he : epsilon ≠ 0) :
    relationPrice epsilon=(horizon epsilon*(4000*epsilon^6)+epsilon^11)*
      Real.exp (50*epsilon^6*horizon epsilon) ∧
    focalPrice epsilon=(horizon epsilon*(3000000*epsilon^6)+epsilon^11)*
      Real.exp (10000*epsilon^6*horizon epsilon) ∧
    partnerPrice epsilon=(horizon epsilon*(1000000*epsilon*(2*epsilon^3*horizon epsilon+epsilon^3))+
      epsilon^11)*Real.exp (10000*epsilon*horizon epsilon)+6000*epsilon := by
  have hd : totalDose epsilon=epsilon*horizon epsilon := (dose_identity he).symm
  rw [relationPrice,focalPrice,partnerPrice,hd]
  constructor
  · congr 1 <;> congr 1 <;> ring
  · constructor
    · congr 1 <;> congr 1 <;> ring
    · congr 3 <;> ring

theorem exp_negative_cubic {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 6/x^3 := by
  have hh := Real.pow_div_factorial_le_exp x hx.le 3
  have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-x)).le
  have he : Real.exp x*Real.exp (-x)=1 := by rw [← Real.exp_add]; simp
  rw [he] at hm
  norm_num at hm
  apply (le_div_iff₀ (pow_pos hx 3)).mpr
  nlinarith

/-- The horizon-weighted original-source failure bill tends to zero
although the exposure duration grows as the inverse learning rate. -/
theorem failure_price_bound {epsilon : ℝ} (he : 0 < epsilon) :
    horizon epsilon*(280*Real.exp (-1/(2*horizon epsilon*epsilon^2))) ≤ failurePrice epsilon := by
  have hH := horizon_positive he
  have hx : 0 < 1/(2*horizon epsilon*epsilon^2) := by positivity
  have hh := exp_negative_cubic hx
  have heq : 6/(1/(2*horizon epsilon*epsilon^2))^3=
      48*(horizon epsilon)^3*epsilon^6 := by field_simp; ring
  rw [heq] at hh
  have hneg : -(1/(2*horizon epsilon*epsilon^2))=(-1)/(2*horizon epsilon*epsilon^2) := by ring
  rw [hneg] at hh
  have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ horizon epsilon*280)
  have hd := dose_identity he.ne'
  calc
    _ ≤ (horizon epsilon*280)*(48*(horizon epsilon)^3*epsilon^6) := by nlinarith
    _ = failurePrice epsilon := by rw [failurePrice,← hd]; ring

theorem fast_decay {x : ℝ} (hx : 100000000 ≤ x) : Real.exp (-x) ≤ 1/100000000 := by
  have hh := Real.add_one_le_exp x
  have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-x)).le
  have he : Real.exp x*Real.exp (-x)=1 := by rw [← Real.exp_add]; simp
  rw [he] at hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (Real.exp_pos (-x)).le]

theorem fast_activity {epsilon nu : ℝ} (he : epsilon ∈ Ioc (0:ℝ) (1/1000000))
    (hnu : nu=(epsilon^3)⁻¹) :
    Real.exp (-nu*(1/4)) ≤ 1/100000000 ∧
      Real.exp (-nu*(epsilon/2)) ≤ 1/100000000 := by
  have h3 := pow_le_pow_left₀ he.1.le he.2 3
  have h2 := pow_le_pow_left₀ he.1.le he.2 2
  norm_num at h3 h2
  simp only [neg_mul]
  constructor
  · apply fast_decay
    rw [hnu,mul_comm,← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos he.1 3)).mpr
    nlinarith
  · have heq : nu*(epsilon/2)=1/(2*epsilon^2) := by rw [hnu]; field_simp [he.1.ne']
    apply fast_decay
    rw [heq]
    apply (le_div_iff₀ (mul_pos (by norm_num) (pow_pos he.1 2))).mpr
    nlinarith

/-- All four finite native bills can be made small together. The
construction is shared once; no desired history is a parameter. -/
theorem select_scale {small failure : ℝ} (hs : 0 < small) (hf : 0 < failure) :
    ∃ epsilon : ℝ,epsilon ∈ Ioc (0 : ℝ) (1/1000000) ∧ epsilon^6 ≤ small ∧
      epsilon^11 ≤ small ∧ relationPrice epsilon ≤ small ∧ focalPrice epsilon ≤ small ∧
      partnerPrice epsilon ≤ 1/1000 ∧ failurePrice epsilon ≤ failure := by
  have hW : ContinuousAt relationPrice 0 := by unfold relationPrice totalDose; fun_prop
  have hV : ContinuousAt focalPrice 0 := by unfold focalPrice totalDose; fun_prop
  have hP : ContinuousAt partnerPrice 0 := by unfold partnerPrice totalDose; fun_prop
  have hF : ContinuousAt failurePrice 0 := by unfold failurePrice totalDose; fun_prop
  have hw : ∀ᶠ e in 𝓝 (0:ℝ),relationPrice e < small :=
    hW.tendsto.eventually (Iio_mem_nhds (by simpa [relationPrice] using hs))
  have hv : ∀ᶠ e in 𝓝 (0:ℝ),focalPrice e < small :=
    hV.tendsto.eventually (Iio_mem_nhds (by simpa [focalPrice] using hs))
  have hp : ∀ᶠ e in 𝓝 (0:ℝ),partnerPrice e < 1/1000 :=
    hP.tendsto.eventually (Iio_mem_nhds (by norm_num [partnerPrice]))
  have hfail : ∀ᶠ e in 𝓝 (0:ℝ),failurePrice e < failure :=
    hF.tendsto.eventually (Iio_mem_nhds (by simpa [failurePrice] using hf))
  have h6 : ∀ᶠ e in 𝓝 (0:ℝ),e^6 < small :=
    (continuous_pow 6).continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa using hs))
  have h11 : ∀ᶠ e in 𝓝 (0:ℝ),e^11 < small :=
    (continuous_pow 11).continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa using hs))
  have hall : ∀ᶠ e in 𝓝[>] (0:ℝ),e∈Ioc (0:ℝ) (1/1000000) ∧ e^6 ≤ small ∧
      e^11 ≤ small ∧ relationPrice e ≤ small ∧ focalPrice e ≤ small ∧
      partnerPrice e ≤ 1/1000 ∧ failurePrice e ≤ failure := by
    filter_upwards [self_mem_nhdsWithin,hw.filter_mono nhdsWithin_le_nhds,
      hv.filter_mono nhdsWithin_le_nhds,hp.filter_mono nhdsWithin_le_nhds,
      hfail.filter_mono nhdsWithin_le_nhds,h6.filter_mono nhdsWithin_le_nhds,
      h11.filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/1000000)).filter_mono nhdsWithin_le_nhds]
      with e he hw hv hp hf h6 h11 he1
    exact ⟨⟨he,he1.le⟩,h6.le,h11.le,hw.le,hv.le,hp.le,hf.le⟩
  exact hall.exists

end
end MindFormal.A695GamesRoles.RetainedCalendar

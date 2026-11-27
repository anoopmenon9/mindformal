import Mathlib

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open scoped BigOperators

variable {I K : Type*} [Fintype I] [Fintype K]

def patternNorm (C : I → ℝ) : ℝ := ∑ i, C i^2
def patternForecast (C v : I → ℝ) : ℝ := ∑ i, C i*v i

def heldValue (C v : I → ℝ) (η τ κ h : ℝ) (i : I) : ℝ :=
  v i+C i/patternNorm C*(τ*κ-patternForecast C v)*
    (1-Real.exp (-(η*patternNorm C/τ)*h))

theorem heldValue_initial (C v : I → ℝ) (η τ κ : ℝ) :
    heldValue C v η τ κ 0=v := by
  funext i
  simp [heldValue]

theorem heldValue_forecast (C v : I → ℝ) (η τ κ h : ℝ) (hC : patternNorm C≠0) :
    patternForecast C (heldValue C v η τ κ h)=
      τ*κ+(patternForecast C v-τ*κ)*Real.exp (-(η*patternNorm C/τ)*h) := by
  dsimp only [patternForecast,heldValue]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have he i : C i*(C i/patternNorm C*(τ*κ-(∑ j, C j*v j))*
      (1-Real.exp (-(η*patternNorm C/τ)*h)))=
      C i^2*((τ*κ-(∑ j, C j*v j))*(1-Real.exp (-(η*patternNorm C/τ)*h))/patternNorm C) := by ring
  simp_rw [he]
  rw [←Finset.sum_mul]
  change patternForecast C v+patternNorm C*((τ*κ-patternForecast C v)*
    (1-Real.exp (-(η*patternNorm C/τ)*h))/patternNorm C)=_
  dsimp only [patternForecast]
  field_simp [hC]
  ring

theorem heldValue_derivative (C v : I → ℝ) (η τ κ h : ℝ)
    (hC : patternNorm C≠0) (hτ : τ≠0) (i : I) :
    HasDerivAt (fun t ↦ heldValue C v η τ κ t i)
      (C i*η*(κ-patternForecast C (heldValue C v η τ κ h)/τ)) h := by
  have he := (((hasDerivAt_id h).const_mul (-(η*patternNorm C/τ))).exp).const_sub 1
  have hd := (he.const_mul (C i/patternNorm C*(τ*κ-patternForecast C v))).const_add (v i)
  convert hd using 1
  · rfl
  · rw [heldValue_forecast C v η τ κ h hC]
    simp only [id_eq]
    field_simp [hC,hτ]
    ring

def accumulatedGain (m0 : ℝ) (m γ δ : K → ℝ) (h : ℝ) : ℝ :=
  m0*h+∑ k, m k/(2*γ k)*(Real.log (1+δ k^2)-
    Real.log (1+δ k^2*Real.exp (-2*γ k*h)))

def decayingGain (m0 : ℝ) (m γ δ : K → ℝ) (h : ℝ) : ℝ :=
  m0+∑ k, m k*(δ k^2*Real.exp (-2*γ k*h)/(1+δ k^2*Real.exp (-2*γ k*h)))

theorem accumulatedGain_initial (m0 : ℝ) (m γ δ : K → ℝ) :
    accumulatedGain m0 m γ δ 0=0 := by simp [accumulatedGain]

theorem accumulatedGain_log_ratio (m0 : ℝ) (m γ δ : K → ℝ) (h : ℝ) :
    accumulatedGain m0 m γ δ h=m0*h+∑ k,
      m k/(2*γ k)*Real.log ((1+δ k^2)/(1+δ k^2*Real.exp (-2*γ k*h))) := by
  simp_rw [Real.log_div (by positivity : 1+δ _^2≠0)
    (by positivity : 1+δ _^2*Real.exp (-2*γ _*h)≠0)]
  rfl

theorem accumulatedGain_derivative (m0 : ℝ) (m γ δ : K → ℝ) (h : ℝ)
    (hγ : ∀ k, γ k≠0) :
    HasDerivAt (accumulatedGain m0 m γ δ) (decayingGain m0 m γ δ h) h := by
  have hd (k : K) : HasDerivAt (fun t ↦ m k/(2*γ k)*
      (Real.log (1+δ k^2)-Real.log (1+δ k^2*Real.exp (-2*γ k*t))))
      (m k*(δ k^2*Real.exp (-2*γ k*h)/(1+δ k^2*Real.exp (-2*γ k*h)))) h := by
    have hp : 0 < 1+δ k^2*Real.exp (-2*γ k*h) := by positivity
    have he := ((((hasDerivAt_id h).const_mul (-2*γ k)).exp).const_mul (δ k^2)).const_add 1
    have hl := ((he.log hp.ne').const_sub (Real.log (1+δ k^2))).const_mul (m k/(2*γ k))
    convert hl using 1
    · rfl
    · simp only [id_eq]
      field_simp [hγ k]
  convert
    ((hasDerivAt_id h).const_mul m0).add
      (HasDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) ↦ hd k)) using 1
  · rfl
  · simp only [decayingGain,mul_one]

def parallelPart (C w : I → ℝ) (j : I) : ℝ := C j/patternNorm C*patternForecast C w
def perpendicularPart (C w : I → ℝ) (j : I) : ℝ := w j-parallelPart C w j

def heldRow (C w : I → ℝ) (binding loss force : ℝ) (clock : ℝ → ℝ) (h : ℝ) (j : I) : ℝ :=
  Real.exp (-binding*clock h)*perpendicularPart C w j+
    Real.exp (-loss*clock h)*parallelPart C w j+
      force/loss*(1-Real.exp (-loss*clock h))*C j

theorem heldRow_initial (C w : I → ℝ) (binding loss force : ℝ)
    {clock : ℝ → ℝ} (hc : clock 0=0) : heldRow C w binding loss force clock 0=w := by
  funext j
  simp [heldRow,hc,perpendicularPart]

theorem parallel_forecast (C w : I → ℝ) (hC : patternNorm C≠0) :
    patternForecast C (parallelPart C w)=patternForecast C w := by
  dsimp only [patternForecast,parallelPart]
  have he j : C j*(C j/patternNorm C*(∑ i, C i*w i))=
      C j^2*((∑ i, C i*w i)/patternNorm C) := by ring
  simp_rw [he]
  rw [←Finset.sum_mul]
  change patternNorm C*(patternForecast C w/patternNorm C)=_
  field_simp [hC]
  rfl

theorem heldRow_forecast (C w : I → ℝ) (binding loss force h : ℝ)
    (clock : ℝ → ℝ) (hC : patternNorm C≠0) :
    patternForecast C (heldRow C w binding loss force clock h)=
      Real.exp (-loss*clock h)*patternForecast C w+
        force/loss*(1-Real.exp (-loss*clock h))*patternNorm C := by
  have hp := parallel_forecast C w hC
  unfold patternForecast heldRow
  have he j : C j*(Real.exp (-binding*clock h)*perpendicularPart C w j+
      Real.exp (-loss*clock h)*parallelPart C w j+
      force/loss*(1-Real.exp (-loss*clock h))*C j)=
      Real.exp (-binding*clock h)*(C j*w j-C j*parallelPart C w j)+
        Real.exp (-loss*clock h)*(C j*parallelPart C w j)+
          (force/loss*(1-Real.exp (-loss*clock h)))*C j^2 := by
    unfold perpendicularPart
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib]
  change Real.exp (-binding*clock h)*(patternForecast C w-patternForecast C (parallelPart C w))+
    Real.exp (-loss*clock h)*patternForecast C (parallelPart C w)+
      (force/loss*(1-Real.exp (-loss*clock h)))*patternNorm C=_
  rw [hp]
  dsimp only [patternForecast]
  ring

theorem heldRow_derivative (C w : I → ℝ) (β receiver drive h : ℝ)
    (hC : patternNorm C≠0)
    (hloss : β*receiver+(1-β)*patternNorm C≠0)
    {clock : ℝ → ℝ} {gain : ℝ} (hc : HasDerivAt clock gain h) (j : I) :
    let binding := β*receiver
    let loss := binding+(1-β)*patternNorm C
    let force := (1-β)*drive+β*receiver
    HasDerivAt (fun t ↦ heldRow C w binding loss force clock t j)
      (gain*((1-β)*C j*(drive-patternForecast C (heldRow C w binding loss force clock h))+
        β*receiver*(C j-heldRow C w binding loss force clock h j))) h := by
  dsimp only
  let binding := β*receiver
  let loss := β*receiver+(1-β)*patternNorm C
  let force := (1-β)*drive+β*receiver
  have hb := (hc.const_mul (-binding)).exp
  have hl := (hc.const_mul (-loss)).exp
  have hd := ((hb.mul_const (perpendicularPart C w j)).add
    (hl.mul_const (parallelPart C w j))).add
      (((hl.const_sub 1).const_mul (force/loss)).mul_const (C j))
  convert hd using 1
  · rfl
  · rw [heldRow_forecast C w binding loss force h clock hC]
    dsimp only [heldRow,perpendicularPart,parallelPart,binding,loss,force]
    field_simp [hC,hloss]
    ring

end
end MindFormal.A617Transaction

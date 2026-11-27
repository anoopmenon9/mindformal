import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C]

def completeForecast (κ : ℝ → ℝ) (Γ v : ℝ → C → ℝ) (t : ℝ) : ℝ :=
  κ t+∑ j, Γ t j*v t j

/-- Differentiate the whole forecast at a zero entering bank. The
derivatives of every Γ are retained until their zero-value factors cancel. -/
theorem complete_forecast_tangent (κ : ℝ → ℝ) (Γ v : ℝ → C → ℝ)
    (κ' : ℝ) (Γ' : C → ℝ) (η : ℝ) (presence : C → ℝ)
    (hκ : HasDerivAt κ κ' 0) (hΓ : ∀ j, HasDerivAt (fun t ↦ Γ t j) (Γ' j) 0)
    (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (presence j*η*κ 0) 0)
    (hv0 : ∀ j, v 0 j=0) :
    HasDerivAt (completeForecast κ Γ v)
      (κ'+η*κ 0*∑ j, presence j*Γ 0 j) 0 := by
  have hh := hκ.add (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ ↦ (hΓ j).mul (hv j)))
  convert hh using 1
  · rfl
  · simp only [hv0,mul_zero,zero_add]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem paired_forecast_tangent (κ : ℝ → ℝ) (Γhi Γlo hi lo : ℝ → C → ℝ)
    (κ' : ℝ) (Γhi' Γlo' : C → ℝ) (ηhi ηlo : ℝ) (presence : C → ℝ)
    (hκ : HasDerivAt κ κ' 0)
    (hΓhi : ∀ j, HasDerivAt (fun t ↦ Γhi t j) (Γhi' j) 0)
    (hΓlo : ∀ j, HasDerivAt (fun t ↦ Γlo t j) (Γlo' j) 0)
    (hΓ0 : Γhi 0=Γlo 0)
    (hhi : ∀ j, HasDerivAt (fun t ↦ hi t j) (presence j*ηhi*κ 0) 0)
    (hlo : ∀ j, HasDerivAt (fun t ↦ lo t j) (presence j*ηlo*κ 0) 0)
    (hhi0 : ∀ j, hi 0 j=0) (hlo0 : ∀ j, lo 0 j=0) :
    HasDerivAt (fun t ↦ completeForecast κ Γhi hi t-completeForecast κ Γlo lo t)
      ((ηhi-ηlo)*κ 0*∑ j, presence j*Γlo 0 j) 0 := by
  convert (complete_forecast_tangent κ Γhi hi κ' Γhi' ηhi presence hκ hΓhi hhi hhi0).sub
    (complete_forecast_tangent κ Γlo lo κ' Γlo' ηlo presence hκ hΓlo hlo hlo0) using 1
  rw [hΓ0]
  ring

/-- The forecast-growth quantity is the derivative of the entire squared
presence, less its full horizon decay. -/
theorem presence_energy_tangent (C₀ : ℝ → C → ℝ) (C' : C → ℝ) (τ : ℝ)
    (hC : ∀ j, HasDerivAt (fun t ↦ C₀ t j) (C' j) 0) :
    HasDerivAt (fun t ↦ ∑ j, C₀ t j^2) (2*∑ j, C₀ 0 j*C' j) 0 ∧
    (∑ j, C₀ 0 j*(C' j-C₀ 0 j/τ))=
      (1/2:ℝ)*(2*∑ j, C₀ 0 j*C' j)-(∑ j, C₀ 0 j^2)/τ := by
  constructor
  · convert HasDerivAt.fun_sum (fun j _ ↦ (hC j).pow 2) using 1
    simp only [Nat.cast_ofNat,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_div]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      ring

/-- If the entire structural bracket has the same initial value and
derivative, differentiating both full products leaves precisely J ΔM'. -/
theorem full_writer_second_difference (Mhi Mlo Jhi Jlo : ℝ → ℝ)
    (Mhi' Mlo' J' : ℝ)
    (hMhi : HasDerivAt Mhi Mhi' 0) (hMlo : HasDerivAt Mlo Mlo' 0)
    (hJhi : HasDerivAt Jhi J' 0) (hJlo : HasDerivAt Jlo J' 0)
    (hM0 : Mhi 0=Mlo 0) (hJ0 : Jhi 0=Jlo 0) :
    HasDerivAt (fun t ↦ Mhi t*Jhi t-Mlo t*Jlo t) (Jlo 0*(Mhi'-Mlo')) 0 := by
  convert (hMhi.mul hJhi).sub (hMlo.mul hJlo) using 1
  rw [hM0,hJ0]
  ring

end
end MindFormal.A640Settings

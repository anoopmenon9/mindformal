import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem event_mean_error (S : Set Ω) (hS : MeasurableSet S)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    {b M π : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hprob : 1-π ≤ μ.real S) (hon : ∀ ω ∈ S,|f ω-g ω| ≤ b)
    (hall : ∀ᵐ ω ∂μ,|f ω-g ω| ≤ M) :
    |(∫ ω,f ω ∂μ)-(∫ ω,g ω ∂μ)| ≤ b+M*π := by
  have hi : Integrable (fun ω ↦ b+M*Sᶜ.indicator (fun _ ↦ (1:ℝ)) ω) μ :=
    (integrable_const _).add (((integrable_const (1:ℝ)).indicator hS.compl).const_mul M)
  have hh : (∫ ω,|f ω-g ω| ∂μ) ≤
      ∫ ω,b+M*Sᶜ.indicator (fun _ ↦ (1:ℝ)) ω ∂μ := by
    apply integral_mono_ae (hf.sub hg).abs hi
    filter_upwards [hall] with ω hω
    by_cases hs : ω ∈ S
    · simpa [hs] using hon ω hs
    · rw [indicator_of_mem (show ω ∈ Sᶜ from hs)]
      change |f ω-g ω| ≤ b+M*1
      linarith only [hω,hb]
  rw [integral_add (integrable_const _)
    (((integrable_const (1:ℝ)).indicator hS.compl).const_mul M),
    integral_const_mul,integral_indicator_const (1:ℝ) hS.compl] at hh
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one,one_mul] at hh
  have hp := measureReal_add_measureReal_compl (μ:=μ) hS
  simp only [probReal_univ] at hp
  have hcomp : μ.real Sᶜ ≤ π := by linarith
  have hbound : (∫ ω,|f ω-g ω| ∂μ) ≤ b+M*π :=
    hh.trans (by gcongr)
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans hbound

omit [IsProbabilityMeasure μ] in
theorem mean_gap_survives (f₁ f₀ g₁ g₀ : Ω → ℝ) {e₁ e₀ : ℝ}
    (h₁ : |(∫ ω,f₁ ω ∂μ)-(∫ ω,g₁ ω ∂μ)| ≤ e₁)
    (h₀ : |(∫ ω,f₀ ω ∂μ)-(∫ ω,g₀ ω ∂μ)| ≤ e₀)
    (hgap : e₁+e₀ < (∫ ω,g₁ ω ∂μ)-(∫ ω,g₀ ω ∂μ)) :
    (∫ ω,f₀ ω ∂μ) < ∫ ω,f₁ ω ∂μ := by
  have hh := abs_le.mp h₁
  have ho := abs_le.mp h₀
  linarith

omit [IsProbabilityMeasure μ] in
theorem uncapped_mean_error (t r : Ω → ℝ) {H b π tail : ℝ}
    (ht : Integrable t μ)
    (htail : Integrable (fun ω ↦ max (t ω-H) 0) μ)
    (hcap : |(∫ ω,min (t ω) H ∂μ)-(∫ ω,r ω ∂μ)| ≤ b+H*π)
    (hprice : (∫ ω,max (t ω-H) 0 ∂μ) ≤ tail) :
    |(∫ ω,t ω ∂μ)-(∫ ω,r ω ∂μ)| ≤ b+H*π+tail := by
  have he : t=(fun ω ↦ min (t ω) H)+(fun ω ↦ max (t ω-H) 0) := by
    funext ω
    dsimp only [Pi.add_apply]
    by_cases hh : t ω ≤ H
    · rw [min_eq_left hh,max_eq_right (by linarith)]
      ring
    · rw [min_eq_right (le_of_not_ge hh),max_eq_left (by linarith)]
      ring
  have hci : Integrable (fun ω ↦ min (t ω) H) μ := by
    have hm : (fun ω ↦ min (t ω) H)=t-(fun ω ↦ max (t ω-H) 0) := by
      funext ω
      have hh := congrFun he ω
      dsimp only [Pi.add_apply,Pi.sub_apply] at *
      linarith
    rw [hm]
    exact ht.sub htail
  have htail0 : 0 ≤ ∫ ω,max (t ω-H) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
  have hei : (∫ ω,t ω ∂μ)=(∫ ω,min (t ω) H ∂μ)+∫ ω,max (t ω-H) 0 ∂μ := by
    conv_lhs => rw [he]
    exact integral_add hci htail
  rw [hei]
  calc
    |(∫ ω,min (t ω) H ∂μ)+(∫ ω,max (t ω-H) 0 ∂μ)-(∫ ω,r ω ∂μ)|
        ≤ |(∫ ω,min (t ω) H ∂μ)-(∫ ω,r ω ∂μ)|+|∫ ω,max (t ω-H) 0 ∂μ| := by
      simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
        abs_add_le ((∫ ω,min (t ω) H ∂μ)-(∫ ω,r ω ∂μ)) (∫ ω,max (t ω-H) 0 ∂μ)
    _ ≤ b+H*π+tail := by rw [abs_of_nonneg htail0];linarith

end
end MindFormal.A641Awareness

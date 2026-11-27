import MindFormal.Tools.Moments
import Mathlib.MeasureTheory.Integral.Prod
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- FR11--FR12 for two probability laws. The coupling is constructed
here; its bad set is the union of the two marginal failures. -/
theorem conditional_pair_mean_bound {Ω : Type*} [MeasurableSpace Ω]
    (μL μH : Measure Ω) [IsProbabilityMeasure μL] [IsProbabilityMeasure μH]
    (goodL goodH : Set Ω) (hL : MeasurableSet goodL) (hH : MeasurableSet goodH)
    (TL TH : Ω → ℝ) (hnL : ∀ ω, 0 ≤ TL ω) (hnH : ∀ ω, 0 ≤ TH ω)
    (hiL : Integrable TL μL) (hiH : MemLp TH 2 μH)
    {pL pH Δ M : ℝ} (hpL : μL.real goodLᶜ ≤ pL) (hpH : μH.real goodHᶜ ≤ pH)
    (hΔ : 0 ≤ Δ) (hM : 0 ≤ M) (hsecond : (∫ ω, TH ω^2 ∂μH) ≤ M^2)
    (hgap : ∀ ωL ∈ goodL, ∀ ωH ∈ goodH, Δ ≤ TL ωL-TH ωH) :
    (1-(pL+pH))*Δ-M*Real.sqrt (pL+pH) ≤ (∫ ω, TL ω ∂μL)-(∫ ω, TH ω ∂μH) := by
  have hbad : (μL.prod μH).real (goodL ×ˢ goodH)ᶜ ≤ pL+pH := by
    rw [compl_prod_eq_union]
    calc
      _ ≤ (μL.prod μH).real (goodLᶜ ×ˢ univ)+
          (μL.prod μH).real (univ ×ˢ goodHᶜ) := measureReal_union_le _ _
      _ = μL.real goodLᶜ+μH.real goodHᶜ := by simp only [measureReal_prod_prod,probReal_univ,mul_one,one_mul]
      _ ≤ _ := add_le_add hpL hpH
  have hmoment : (∫ ω : Ω × Ω, (TH ω.2)^2 ∂μL.prod μH) ≤ M^2 := by
    calc
      _ = μL.real univ • (∫ ω, TH ω^2 ∂μH) := integral_fun_snd (fun ω ↦ TH ω^2)
      _ ≤ M^2 := by simpa only [probReal_univ,one_smul] using hsecond
  have hg := live_mean_gap (μL.prod μH) (goodL ×ˢ goodH) (hL.prod hH)
    (fun ω ↦ TL ω.1) (fun ω ↦ TH ω.2) (fun ω ↦ hnL ω.1) (fun ω ↦ hnH ω.2)
    (hiL.comp_fst μH) (hiH.comp_measurePreserving measurePreserving_snd)
    hΔ hM hmoment hbad (fun ω hω ↦ hgap ω.1 hω.1 ω.2 hω.2)
  simpa only [integral_fun_fst,integral_fun_snd,probReal_univ,one_smul] using hg

/-- A low group changes and a high group repeats on their respective
good sets. Only their already normalized failure probabilities are used. -/
theorem conditional_change_gap {Ω : Type*} [MeasurableSpace Ω]
    (μL μH : Measure Ω) [IsProbabilityMeasure μL] [IsProbabilityMeasure μH]
    (goodL goodH change : Set Ω) (hL : MeasurableSet goodL)
    {pL pH : ℝ} (hpL : μL.real goodLᶜ ≤ pL) (hpH : μH.real goodHᶜ ≤ pH)
    (hlow : goodL ⊆ change) (hhigh : goodH ⊆ changeᶜ) :
    1-pL-pH ≤ μL.real change-μH.real change := by
  have hm := probReal_add_probReal_compl (μ := μL) hL
  have hl := measureReal_mono (μ := μL) hlow
  have hh := measureReal_mono (μ := μH)
    (show change ⊆ goodHᶜ from fun ω hc hg ↦ hhigh hg hc)
  linarith

end
end MindFormal

import MindFormal.Example.A695LearningValue.LearningLeading
import MindFormal.Tools.A695LearningValue.LearningPhases

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission A595Carried.OmissionLeading
open LearningKernels

variable {N : ℕ}

theorem conv_congr_Ioo {ν x t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ}
    (h : ∀ s ∈ Ioo 0 t, f s = g s) : expConv ν x f t=expConv ν x g t := by
  have hi : (∫ s in (0 : ℝ)..t,Real.exp (ν*s)*f s)=
      ∫ s in (0 : ℝ)..t,Real.exp (ν*s)*g s := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    dsimp only
    rw [h s hs]
  unfold expConv
  rw [hi]

theorem baseX_phase (D : Display N) (u : Fin N → ℝ)
    {a t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Ioo a (a + t), D.input s = u) (i : Fin N) :
    baseX D i (a+t)=flowX (normalizedTarget 1 0 u i) (baseX D i a) t := by
  have he := expConv_restart (ν := 1) (x := 0) (baseTarget D i)
    (baseTarget_integrable D i 0 a) (baseTarget_integrable D i a (a+t))
  change expConv 1 0 (baseTarget D i) (a+t)=_
  rw [he]
  have hc : expConv 1 (baseX D i a) (fun s ↦ baseTarget D i (a+s)) t=
      expConv 1 (baseX D i a) (fun _ ↦ normalizedTarget 1 0 u i) t := by
    apply conv_congr_Ioo ht
    intro s hs
    unfold baseTarget
    rw [hu (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩]
  change expConv 1 (baseX D i a) (fun s ↦ baseTarget D i (a+s)) t=_
  rw [hc,conv_const]
  unfold flowX Z0
  ring

theorem baseR_phase (D : Display N) (u : Fin N → ℝ)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hu : ∀ s ∈ Ioo a (a + t), D.input s = u) (i : Fin N) :
    baseR D i (a+t)=flowR (normalizedTarget 1 0 u i) (baseX D i a) (baseR D i a) t := by
  have hsub : uIcc a (a+t) ⊆ uIcc 0 (a+t) := by
    rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (add_nonneg ha ht)]
    exact Icc_subset_Icc ha le_rfl
  have he := expConv_restart (ν := 1) (x := 0) (baseX D i)
    (baseX_integrable D i ha) ((baseX_integrable D i (add_nonneg ha ht)).mono_set hsub)
  change expConv 1 0 (baseX D i) (a+t)=_
  rw [he]
  have hc : expConv 1 (baseR D i a) (fun s ↦ baseX D i (a+s)) t=
      expConv 1 (baseR D i a)
        (flowX (normalizedTarget 1 0 u i) (baseX D i a)) t := by
    apply conv_congr_Ioo ht
    intro s hs
    exact baseX_phase D u hs.1.le (fun v hv ↦ hu v
      ⟨hv.1,by linarith [hv.2,hs.2]⟩) i
  change expConv 1 (baseR D i a) (fun s ↦ baseX D i (a+s)) t=_
  rw [hc,conv_flowX]

theorem coefficient_phase (P : Parameters) (D : Display N) (u : Fin N → ℝ)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hu : ∀ s ∈ Ioo a (a + t), D.input s = u) (i j : Fin N) :
    coefficient P D i j (a+t)-coefficient P D i j a=
      phaseDose P.β (u i) (normalizedTarget 1 0 u i) (normalizedTarget 1 0 u j)
        (baseX D i a) (baseX D j a) (baseR D j a) t := by
  let f := fun s ↦ baseR D j s*((1-P.β)*D.input s i+P.β*baseX D i s)
  have hsub : uIcc a (a+t) ⊆ uIcc 0 (a+t) := by
    rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (add_nonneg ha ht)]
    exact Icc_subset_Icc ha le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (coefficient_integrable P D i j ha)
    ((coefficient_integrable P D i j (add_nonneg ha ht)).mono_set hsub)
  have he : coefficient P D i j (a+t)-coefficient P D i j a=
      ∫ s in a..(a+t),f s := by
    change (∫ s in (0 : ℝ)..(a+t),f s)-(∫ s in (0 : ℝ)..a,f s)=_
    change (∫ s in (0 : ℝ)..a,f s)+(∫ s in a..(a+t),f s)=
      ∫ s in (0 : ℝ)..(a+t),f s at hsplit
    linarith
  rw [he]
  have hshift := intervalIntegral.integral_comp_add_left f a (a := 0) (b := t)
  simp only [add_zero] at hshift
  rw [← hshift,← phaseDose_integral]
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro s hs
  have hp : ∀ v ∈ Ioo a (a+s),D.input v=u := by
    intro v hv
    exact hu v ⟨hv.1,by linarith [hv.2,hs.2]⟩
  dsimp [f]
  rw [baseX_phase D u hs.1.le hp i,baseR_phase D u ha hs.1.le hp j,
    hu (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩]

end
end MindFormal.A695LearningValue.LearningLeading

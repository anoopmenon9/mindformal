import MindFormal.Tools.A678NativeEncounter.FloorIdentity

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped Topology

def selectPath {H : ℝ} {I K : Type*} (idx : K → I)
    (x : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, K → ℝ) :=
  ⟨fun t k ↦ x t (idx k), continuous_pi fun k ↦ (continuous_apply (idx k)).comp x.continuous⟩

def selectNormal {H : ℝ} {I K : Type*} {hH : 0 ≤ H}
    {lo hi : I → Option ℝ} {x : C(HorizonTime H, I → ℝ)}
    (idx : K → I) (p : NormalPath hH lo hi x) :
    NormalPath hH (lo ∘ idx) (hi ∘ idx) (selectPath idx x) where
  lower := selectPath idx p.lower
  upper := selectPath idx p.upper
  lower_mono k := p.lower_mono (idx k)
  upper_mono k := p.upper_mono (idx k)
  lower_zero := funext fun k ↦ congrFun p.lower_zero (idx k)
  upper_zero := funext fun k ↦ congrFun p.upper_zero (idx k)
  lower_range k := p.lower_range (idx k)
  upper_range k := p.upper_range (idx k)
  lower_absent k := p.lower_absent (idx k)
  upper_absent k := p.upper_absent (idx k)
  lower_support k := p.lower_support (idx k)
  upper_support k := p.upper_support (idx k)

theorem select_integrable {H : ℝ} {I K : Type*} [Fintype I] [Fintype K]
    (idx : K → I) (f : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H) :
    IntervalIntegrable (fun t k ↦ f t (idx k)) volume 0 H := by
  constructor <;> apply Integrable.of_eval <;> intro k
  · exact hf.1.eval (idx k)
  · exact hf.2.eval (idx k)

/-- Restriction to a closed subsystem preserves the literal reflected
integral equation; unselected native rows remain in the original run. -/
theorem select_forcing {H : ℝ} {I K : Type*} [Fintype I] [Fintype K]
    (hH : 0 ≤ H) (idx : K → I) (r : I → Bool)
    (f : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (a : I → ℝ) (w x : C(HorizonTime H, I → ℝ))
    (p : NormalPath hH (fun i ↦ if r i then some 0 else none) (fun _ ↦ none) x)
    (hx : ∀ t, x t = forcingInput hH f hf a w t + p.correction t) :
    reflectedForcing hH (r ∘ idx) (fun t k ↦ f t (idx k))
      (select_integrable idx f hf) (a ∘ idx) (selectPath idx w) = selectPath idx x := by
  let q := selectNormal idx p
  have he (t : HorizonTime H) : selectPath idx x t =
      forcingInput hH (fun s k ↦ f s (idx k)) (select_integrable idx f hf)
        (a ∘ idx) (selectPath idx w) t + q.correction t := by
    funext k
    have hs : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 H := by
      rw [uIcc_of_le t.property.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2
    have h1 := (ContinuousLinearMap.proj (idx k) : (I → ℝ) →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (hf.mono_set hs)
    have h2 := (ContinuousLinearMap.proj k : (K → ℝ) →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm ((select_integrable idx f hf).mono_set hs)
    simp only [ContinuousLinearMap.proj_apply] at h1 h2
    have hh := congrFun (hx t) (idx k)
    change x t (idx k) = a (idx k) + (∫ s in (0 : ℝ)..(t : ℝ), f s) (idx k) +
      w t (idx k) + (p.lower t (idx k) - p.upper t (idx k)) at hh
    change x t (idx k) = a (idx k) + (∫ s in (0 : ℝ)..(t : ℝ), fun k ↦ f s (idx k)) k +
      w t (idx k) + (p.lower t (idx k) - p.upper t (idx k))
    rw [← h2]
    rw [← h1] at hh
    exact hh
  apply A678NativeEncounter.normal_floor_identity hH (r ∘ idx) _ _ (selectPath idx x) q he
  intro k hk
  have hh := congrFun (he ⟨0, le_rfl, hH⟩) k
  have hz : q.correction ⟨0, le_rfl, hH⟩ = 0 := by
    simp [NormalPath.correction, q.lower_zero, q.upper_zero]
  rw [hz] at hh
  simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hh
  rw [← hh]
  exact p.lower_range (idx k) 0 (by simp only [Function.comp_apply] at hk; simp [hk]) _

end
end MindFormal.A695LearningValue

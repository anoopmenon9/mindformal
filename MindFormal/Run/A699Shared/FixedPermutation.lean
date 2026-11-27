import MindFormal.Run.RetellingSeparation.PhysicalPermutation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ContentPermutation
variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def permutePhysicalPath (e : Fin N ≃ Fin N)
    (x : C(HorizonTime H, MindState (Fin N) n T Λ)) :
    C(HorizonTime H, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ state e (x t), continuous_pi fun c ↦
    (continuous_apply (coord e c)).comp x.continuous⟩

/-- Relabeling the full fixed-input physical equation transports both
writers, all values, traces and the zero-only activity reflection. This
is a path identity, with the original driver relabeled coordinatewise;
it supplies no distributional symmetry or native event as a premise. -/
theorem physicalFixedSolution_permute (hH : 0 ≤ H)
    (d : MindDriftData (Fin N) n T Λ) (e : Fin N ≃ Fin N)
    (u q u' q' : ℝ → Fin N → ℝ)
    (hu : ∀ t ∈ Icc 0 H, ∀ i, u' t i = u t (e i))
    (hq : ∀ t ∈ Icc 0 H, ∀ i, q' t i = q t (e i))
    (hr : ∀ t ∈ Icc 0 H, d.reward (u' t) = d.reward (u t))
    (a : MindState (Fin N) n T Λ)
    (w x : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hx : PhysicalFixedSolution hH d u q a w x) :
    PhysicalFixedSolution hH d u' q' (state e a)
      (permutePhysicalPath e w) (permutePhysicalPath e x) := by
  let y := permutePhysicalPath e x
  let f₀ := fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)
  let f₁ := fun t ↦ assembledDrift d (u' t) (q' t) (y.IccExtend hH t)
  have hf (t : ℝ) (ht : t ∈ Icc 0 H) : f₁ t = state e (f₀ t) :=
    RetellingSeparation.transported_drift e d _ _ _ _ (hu t ht) (hq t ht) (hr t ht) _
  let L : MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ :=
    ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.proj (coord e c)
  obtain ⟨hi₀,hfx⟩ := hx.2.2
  have hi₁ : IntervalIntegrable f₁ volume 0 H := by
    have hi : IntervalIntegrable (fun t ↦ L (f₀ t)) volume 0 H :=
      ⟨L.integrable_comp hi₀.1,L.integrable_comp hi₀.2⟩
    apply hi.congr
    intro t ht
    rw [uIoc_of_le hH] at ht
    exact (hf t ⟨ht.1.le,ht.2⟩).symm
  let free := forcingInput hH f₁ hi₁ (state e a) (permutePhysicalPath e w)
  let free₀ := forcingInput hH f₀ hi₀ a w
  have he (t : HorizonTime H) : (∫ s in (0 : ℝ)..(t : ℝ), f₁ s) =
      L (∫ s in (0 : ℝ)..(t : ℝ), f₀ s) := by
    have hsub : uIcc 0 (t : ℝ) ⊆ uIcc 0 H := by
      rw [uIcc_of_le t.property.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2
    rw [← L.intervalIntegral_comp_comm (hi₀.mono_set hsub)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    exact hf s ⟨hs.1,hs.2.trans t.property.2⟩
  have hfree (t : HorizonTime H) : free t = state e (free₀ t) := by
    funext c
    change a (coord e c) + (∫ s in (0 : ℝ)..(t : ℝ),f₁ s) c + w t (coord e c) =
      a (coord e c) + (∫ s in (0 : ℝ)..(t : ℝ),f₀ s) (coord e c) + w t (coord e c)
    rw [he]
    rfl
  refine ⟨congrArg (state e) hx.1, ?_,hi₁,?_⟩
  · intro t
    exact ⟨fun i ↦ (hx.2.1 t).1 (e i),fun i ↦ (hx.2.1 t).2 (e i)⟩
  · apply ContinuousMap.ext
    intro t
    funext c
    have hb := congrArg (fun p : C(HorizonTime H, MindState (Fin N) n T Λ) ↦
      p t (coord e c)) hfx
    have hc : pathCoordinate free c = pathCoordinate free₀ (coord e c) := by
      ext s
      exact congrFun (hfree s) c
    change (if mindFloor c then floorReflection (pathCoordinate free c)
      else pathCoordinate free c) t = x t (coord e c)
    change (if mindFloor (coord e c) then floorReflection (pathCoordinate free₀ (coord e c))
      else pathCoordinate free₀ (coord e c)) t = _ at hb
    rw [ContentPermutation.floor] at hb
    rw [hc]
    exact hb

end
end MindFormal.A699Shared

import MindFormal.Run.PhysicalPermutation
import MindFormal.Run.RetellingSeparation.DriftPermutation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Exact transport of an original fixed-history response between distinct
primitive worlds, with the original additive drivers relabeled. -/
theorem permuted_candidate_fixed (D E : PhysicalCouplingData H N n T Λ)
    (h k : ClockHistories N) (e : Fin N ≃ Fin N)
    (hd : E.data = D.data) (hs : E.start.val = state e D.start.val)
    (hw : ∀ t, E.driver t = state e (D.driver t))
    (hu : ∀ t ∈ Icc 0 H, ∀ i, E.world.input (k false).val t i =
      D.world.input (h false).val t (e i))
    (hq : ∀ t ∈ Icc 0 H, ∀ i, historyPulse (E.pause true) (k true).val t i =
      historyPulse (D.pause true) (h true).val t (e i))
    (hr : ∀ t ∈ Icc 0 H, D.data.reward (E.world.input (k false).val t) =
      D.data.reward (D.world.input (h false).val t)) :
    PhysicalFixedSolution E.horizon_nonneg E.data (E.world.input (k false).val)
      (historyPulse (E.pause true) (k true).val) E.start.val E.driver
        (physicalPathValue (candidate D h e)) := by
  let f₀ := fun t ↦ assembledDrift D.data (D.world.input (h false).val t)
    (historyPulse (D.pause true) (h true).val t)
    ((D.response h).IccExtend D.horizon_nonneg t)
  let f₁ := fun t ↦ assembledDrift E.data (E.world.input (k false).val t)
    (historyPulse (E.pause true) (k true).val t)
    ((physicalPathValue (candidate D h e)).IccExtend D.horizon_nonneg t)
  have hi₀ : IntervalIntegrable f₀ volume 0 H := (physical_response_spec D h).2.2.choose
  have hf (t : ℝ) (ht : t ∈ Icc 0 H) : f₁ t = state e (f₀ t) :=
    by
      dsimp only [f₁,f₀]
      rw [hd]
      exact transported_drift e D.data _ _ _ _ (hu t ht) (hq t ht) (hr t ht) _
  let L : MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ :=
    ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.proj (coord e c)
  have hi₁ : IntervalIntegrable f₁ volume 0 H := by
    have hi : IntervalIntegrable (fun t ↦ L (f₀ t)) volume 0 H :=
      ⟨L.integrable_comp hi₀.1,L.integrable_comp hi₀.2⟩
    apply hi.congr
    intro t ht
    rw [uIoc_of_le D.horizon_nonneg] at ht
    exact (hf t ⟨ht.1.le,ht.2⟩).symm
  let free := forcingInput E.horizon_nonneg f₁ hi₁ E.start.val E.driver
  have hfree (t : HorizonTime H) : free t = state e (D.freePath h t) := by
    have hsub : uIcc 0 (t:ℝ) ⊆ uIcc 0 H := by
      rw [uIcc_of_le t.property.1,uIcc_of_le D.horizon_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2
    have he : (∫ s in (0:ℝ)..(t:ℝ), f₁ s) = L (∫ s in (0:ℝ)..(t:ℝ), f₀ s) := by
      rw [← L.intervalIntegral_comp_comm (hi₀.mono_set hsub)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      exact hf s ⟨hs.1,hs.2.trans t.property.2⟩
    funext c
    change E.start.val c + (∫ s in (0:ℝ)..(t:ℝ),f₁ s) c + E.driver t c =
      D.start.val (coord e c) + (∫ s in (0:ℝ)..(t:ℝ),f₀ s) (coord e c) +
        D.driver t (coord e c)
    rw [he,congrFun hs c,congrFun (hw t) c]
    rfl
  refine ⟨?_,fun t ↦ (candidate D h e t).property,hi₁,?_⟩
  · change state e (D.response h ⟨0,le_rfl,D.horizon_nonneg⟩) = _
    rw [(physical_response_spec D h).1]
    exact hs.symm
  · apply ContinuousMap.ext
    intro t
    funext c
    have hb := congrArg (fun p : C(HorizonTime H, MindState (Fin N) n T Λ) ↦ p t (coord e c))
      (physical_response_reflected D h)
    have hc : pathCoordinate free c = pathCoordinate (D.freePath h) (coord e c) := by
      apply ContinuousMap.ext
      intro s
      exact congrFun (hfree s) c
    change (if mindFloor c then floorReflection (pathCoordinate free c)
      else pathCoordinate free c) t = (D.response h t) (coord e c)
    change (if mindFloor (coord e c) then floorReflection
      (pathCoordinate (D.freePath h) (coord e c)) else
        pathCoordinate (D.freePath h) (coord e c)) t = _ at hb
    rw [floor] at hb
    rw [hc]
    exact hb


end
end MindFormal.RetellingSeparation

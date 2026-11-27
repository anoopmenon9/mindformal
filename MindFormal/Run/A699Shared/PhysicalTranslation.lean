import MindFormal.Run.PhysicalCoupledUniqueness
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Translate signed relation/value coordinates while preserving the physical
activity and trace domain. This is a candidate path, not an assumed solution. -/
def translatedPath (x : C(HorizonTime H, PhysicalState N n T Λ))
    (c : MindState (Fin N) n T Λ)
    (hx : ∀ i, mindActivity c i = 0) (hr : ∀ i l, mindTrace c i l = 0) :
    C(HorizonTime H, PhysicalState N n T Λ) :=
  ⟨fun t ↦ ⟨(x t).val + c, by
    constructor
    · intro i
      change 0 ≤ mindActivity (x t).val i + mindActivity c i
      rw [hx, add_zero]
      exact (x t).property.1 i
    · intro i l
      change 0 ≤ mindTrace (x t).val i l + mindTrace c i l
      rw [hr, add_zero]
      exact (x t).property.2 i l⟩, by
    exact Continuous.subtype_mk ((continuous_subtype_val.comp x.continuous).add
      continuous_const) _⟩

/-- A verified translation of the original drift along a constructed response
identifies the response of a second physical system. Takes the primitive
finite data, their actual histories, equal innovations, translated starts,
and the explicit drift substitution. Provides equality of whole paths by
fixed-history uniqueness. A consumer proves the substitution from its chosen
coefficients; no native winner or path equality is input. -/
theorem physical_response_translation
    (D E : PhysicalCouplingData H N n T Λ) (h k : ClockHistories N)
    (c : MindState (Fin N) n T Λ)
    (hx : ∀ i, mindActivity c i = 0) (hr : ∀ i l, mindTrace c i l = 0)
    (hs : E.start.val = D.start.val + c) (hw : E.driver = D.driver)
    (hf : ∀ t ∈ Icc 0 H,
      assembledDrift E.data (E.world.input (k false).val t)
        (historyPulse (E.pause true) (k true).val t)
        ((D.response h).IccExtend D.horizon_nonneg t + c) =
      assembledDrift D.data (D.world.input (h false).val t)
        (historyPulse (D.pause true) (h true).val t)
        ((D.response h).IccExtend D.horizon_nonneg t)) :
    translatedPath (D.physicalPath h) c hx hr = E.physicalPath k := by
  let f := fun t ↦ assembledDrift D.data (D.world.input (h false).val t)
    (historyPulse (D.pause true) (h true).val t)
    ((D.response h).IccExtend D.horizon_nonneg t)
  let g := fun t ↦ assembledDrift E.data (E.world.input (k false).val t)
    (historyPulse (E.pause true) (k true).val t)
    ((physicalPathValue (translatedPath (D.physicalPath h) c hx hr)).IccExtend
      E.horizon_nonneg t)
  have he (t : ℝ) (ht : t ∈ Icc 0 H) : g t = f t := hf t ht
  have hi : IntervalIntegrable f volume 0 H := (physical_response_spec D h).2.2.choose
  have hg : IntervalIntegrable g volume 0 H := hi.congr_uIoo (by
    rw [uIoo_of_le D.horizon_nonneg]
    intro t ht
    exact (he t ⟨ht.1.le, ht.2.le⟩).symm)
  apply physical_candidate_response E _ k
  refine ⟨?_, fun t ↦ (translatedPath (D.physicalPath h) c hx hr t).property, hg, ?_⟩
  · change (D.response h ⟨0, le_rfl, D.horizon_nonneg⟩) + c = E.start.val
    rw [(physical_response_spec D h).1]
    exact hs.symm
  · let free := forcingInput E.horizon_nonneg g hg E.start.val E.driver
    have hefree (t : HorizonTime H) : free t = D.freePath h t + c := by
      have hint : (∫ s in (0 : ℝ)..(t : ℝ), g s) = ∫ s in (0 : ℝ)..(t : ℝ), f s := by
        apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
        intro s hs'
        exact he s ⟨hs'.1.le, hs'.2.le.trans t.property.2⟩
      change E.start.val + (∫ s in (0 : ℝ)..(t : ℝ), g s) + E.driver t =
        D.start.val + (∫ s in (0 : ℝ)..(t : ℝ), f s) + D.driver t + c
      rw [hs, hw, hint]
      abel
    apply ContinuousMap.ext
    intro t
    funext j
    have hd := congrArg (fun p : C(HorizonTime H, MindState (Fin N) n T Λ) ↦ p t j)
      (physical_response_reflected D h)
    change (if mindFloor j then floorReflection (pathCoordinate free j)
      else pathCoordinate free j) t = D.response h t j + c j
    change (if mindFloor j then floorReflection (pathCoordinate (D.freePath h) j)
      else pathCoordinate (D.freePath h) j) t = D.response h t j at hd
    by_cases hj : mindFloor j = true
    · have hc : c j = 0 := by
        rcases j with j | (j | (j | j))
        · simp [mindFloor] at hj
        · exact hx j
        · simp [mindFloor] at hj
        · simp [mindFloor] at hj
      have hp : pathCoordinate free j = pathCoordinate (D.freePath h) j := by
        ext s
        change free s j = D.freePath h s j
        rw [hefree]
        change D.freePath h s j + c j = D.freePath h s j
        rw [hc, add_zero]
      simpa only [hj, ite_true, hc, add_zero, hp] using hd
    · simp only [hj] at hd ⊢
      change free t j = _
      rw [hefree]
      exact congrArg (fun z ↦ z + c j) hd

end
end MindFormal.A699Shared

import MindFormal.Run.GroupsWorld.PhysicalLoadingBounds
import MindFormal.Run.GroupsWorld.InputProperties
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The primitive physical admission constructs the analytic full-row data.
Physical coefficient agreement is proved, rather than supplied as a native
solution or record identification field. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ]

theorem HSInstanceAdmission.extended_trace_zero {I : EquationInstance N n V Λ J}
    (hI : HSInstanceAdmission I) (z : MindArguments (Fin N) n V Λ) (i : Fin N) (l : Λ) (j : J) :
    extendedPhysicalLoading hI.rows z (.inr (.inr (.inr (i, l)))) j = 0 := by
  let P : HilbertLoading (CoordinateIndex (Fin N) n V Λ) J →L[ℝ] HilbertRow J :=
    PiLp.proj 2 (fun _ ↦ HilbertRow J) (.inr (.inr (.inr (i, l))))
  have hp : P (extendedPhysicalLoading hI.rows z) = 0 := by
    rw [extendedPhysicalLoading, map_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [map_smul]
    change modeProductWeight z.2.1 b • hI.rows _ (.inr (.inr (.inr (i, l)))) = 0
    rw [hI.trace_rows_zero, smul_zero]
  exact congrArg (fun r : HilbertRow J ↦ r j) hp

def HSInstanceAdmission.nativeLoading {I : EquationInstance N n V Λ J}
    (hI : HSInstanceAdmission I) : NativeHSLoading (Fin N) n V Λ J where
  amp := extendedPhysicalLoading hI.rows
  regular := extendedPhysicalLoading_regular hI.amplitude_lipschitz
  growth := by
    obtain ⟨G, hG, hg⟩ := extendedPhysicalLoading_growth hI.amplitude_growth
    exact ⟨G, hG, fun u q s _ ↦ hg u q s⟩
  base_bound := by
    obtain ⟨G, hG, hb⟩ := hI.physical_base_bound
    exact ⟨Fintype.card (Fin N → Bool) * G, by positivity,
      fun u q s ↦ extendedPhysicalLoading_base_bound hb (u, q, s)⟩
  trace_zero := fun u q s i l j ↦ hI.extended_trace_zero (u, q, s) i l j

theorem HSInstanceAdmission.nativeLoading_eq {I : EquationInstance N n V Λ J}
    (hI : HSInstanceAdmission I) (u q : Fin N → ℝ) (s : MindState (Fin N) n V Λ)
    (hu : 0 ≤ u) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (hs : PhysicalMindState s)
    (c : CoordinateIndex (Fin N) n V Λ) (j : J) :
    hI.nativeLoading.amp (u, q, s) c j = I.amplitude (s, u, q) c j := by
  change extendedPhysicalLoading hI.rows (u, q, s) c j = _
  rw [extendedPhysicalLoading_eq hI.rows u q s hu hq hs]
  exact hI.coordinate _ _ _

end
end MindFormal.GroupsWorld

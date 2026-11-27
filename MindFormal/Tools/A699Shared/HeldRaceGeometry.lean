import MindFormal.Tools.A699Shared.HeldStrict
import MindFormal.Tools.A699Shared.SymmetricRace
import MindFormal.Tools.A699Shared.BrownianPathLaw
import MindFormal.Tools.A699Shared.ReferenceRace
import Mathlib.Probability.IdentDistribIndep
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

theorem compactFirstHit_order (H : ℝ≥0) (α : ℝ)
    (x y : C(HorizonTime (H : ℝ), ℝ)) (hxy : ∀ t, x t ≤ y t) :
    compactFirstHit H.coe_nonneg α y ≤ compactFirstHit H.coe_nonneg α x := by
  rcases compactFirstHit_finite_or_top H α x with hh | hh
  · obtain ⟨t, ht, hx, _⟩ := compactFirstHit_attained H α x hh
    rw [ht]
    exact compactFirstHit_le_of_hit H.coe_nonneg α y t (hx.trans (hxy t))
  · rw [hh]
    exact le_top

def heldClock (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (start α T : ℝ)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) : ℝ≥0∞ :=
  compactFirstHit H.coe_nonneg α (heldPath ν G H T start w)

theorem heldClock_measurable (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (start α T : ℝ) :
    Measurable (heldClock ν G H start α T) :=
  (compactFirstHit_measurable H.coe_nonneg α).comp (heldPath_measurable ν G H T start)

theorem heldClock_antitone (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) {start : ℝ}
    (hs : 0 ≤ start) (α : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    Antitone (fun T ↦ heldClock ν G H start α T w) := by
  intro T S hTS
  exact compactFirstHit_order H α _ _ (held_target_order H.coe_nonneg ν hs hTS _)

def heldRaceEvent {I : Type*} (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (start α : ℝ)
    (T : I → ℝ) (i : I) : Set (I → C(Icc (0 : ℝ≥0) H, ℝ)) :=
  strictFirst (fun j w ↦ heldClock ν G H start α (T j) (w j)) i H

theorem heldRaceEvent_measurable {n : ℕ} (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0)
    (start α : ℝ) (T : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    MeasurableSet (heldRaceEvent ν G H start α T i) :=
  strictFirst_measurable _
    (fun j ↦ (heldClock_measurable ν G H start α (T j)).comp (measurable_pi_apply j)) i H

/-- Swapping two original driving paths gives the exact winning-event
inclusion when their targets are ordered. All other competitors and the
deadline are unchanged; no-arrival outcomes remain outside both events. -/
theorem heldRace_swap_subset {I : Type*} [DecidableEq I]
    (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) {start : ℝ} (hs : 0 ≤ start)
    (α : ℝ) (T : I → ℝ) {i j : I} (hij : i ≠ j) (hT : T j ≤ T i) :
    (fun w : I → C(Icc (0 : ℝ≥0) H, ℝ) ↦ w ∘ Equiv.swap i j) ⁻¹'
        heldRaceEvent ν G H start α T j ⊆ heldRaceEvent ν G H start α T i := by
  intro w hw
  have hj : heldClock ν G H start α (T j) (w i) ≤ H := by
    simpa only [Function.comp_apply, Equiv.swap_apply_right] using hw.1
  have hij' : heldClock ν G H start α (T j) (w i) <
      heldClock ν G H start α (T i) (w j) := by
    simpa only [Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left] using hw.2 i hij
  have hi := heldClock_antitone ν G H hs α (w i) hT
  have hj' := heldClock_antitone ν G H hs α (w j) hT
  refine ⟨hi.trans hj, fun k hki ↦ ?_⟩
  by_cases hkj : k = j
  · subst k
    exact hi.trans_lt (hij'.trans_le hj')
  · have hk := hw.2 k hkj
    have he : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
    simp only [Function.comp_apply, Equiv.swap_apply_right, he] at hk
    exact hi.trans_lt hk

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

omit [Finite I] in
theorem sourcePaths_identDistrib (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (i j : I) :
    IdentDistrib (fun ω ↦ sourcePaths hB H ω i) (fun ω ↦ sourcePaths hB H ω j) μ μ := by
  apply continuous_paths_identDistrib
    ((measurable_pi_apply i).comp (sourcePaths_measurable hB H))
    ((measurable_pi_apply j).comp (sourcePaths_measurable hB H))
  exact (brownian_product_law (continuousSource_brownian hB i) (continuousSource_brownian hB j)
    (continuousSource_measurable hB i) (continuousSource_measurable hB j)).comp
      (show Measurable (fun f : ℝ≥0 → ℝ ↦ fun t : Icc (0 : ℝ≥0) H ↦ f t) by fun_prop)

/-- The joint original continuous Brownian paths are invariant in law
under every permutation of the finite source indices. -/
theorem sourcePaths_permutation (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (e : I ≃ I) :
    IdentDistrib (fun ω i ↦ sourcePaths hB H ω (e i)) (sourcePaths hB H) μ μ :=
  IdentDistrib.pi (fun i ↦ sourcePaths_identDistrib hB H (e i) i)
    ((A617Settling.sourcePaths_independent hB H).precomp e.injective)
    (A617Settling.sourcePaths_independent hB H)

end
end MindFormal.A699Shared

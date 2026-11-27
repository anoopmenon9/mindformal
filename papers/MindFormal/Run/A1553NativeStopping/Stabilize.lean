/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.Replay

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ContinuousMap A1067NativeFlowKernel
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

section DiscreteLimit
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y]

private def stableAt (a : ℕ → Y) (k : ℕ) : Prop := ∀ j ≥ k, a j = a k

private def stableValue (a : ℕ → Y) (fallback : Y) : Y :=
  if h : ∃ k, stableAt a k then a h.choose else fallback

omit [MeasurableSpace Y] [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [BorelSpace Y] in
private theorem stableValue_eq {a : ℕ → Y} {fallback : Y} {k : ℕ} (hk : stableAt a k) :
    stableValue a fallback = a k := by
  unfold stableValue
  split
  next h =>
    exact (h.choose_spec (max k h.choose) (le_max_right _ _)).symm.trans
      (hk (max k h.choose) (le_max_left _ _))
  next h => exact (h ⟨k, hk⟩).elim

private theorem measurable_stableValue {a : ℕ → X → Y} {fallback : X → Y}
    (ha : ∀ k, Measurable (a k)) (hf : Measurable fallback) :
    Measurable (fun x ↦ stableValue (fun k ↦ a k x) (fallback x)) := by
  intro s hs
  let E (k : ℕ) : Set X := {x | stableAt (fun j ↦ a j x) k}
  have hm (k : ℕ) : MeasurableSet (E k) := by
    have he : E k = ⋂ j : ℕ, if k ≤ j then {x | a j x = a k x} else univ := by
      ext x
      simp only [E, stableAt, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h j
        split_ifs with hj
        · exact h j hj
        · exact mem_univ _
      · intro h j hj
        simpa only [hj, ite_true, mem_ofPred_eq] using h j
    rw [he]
    exact MeasurableSet.iInter fun j ↦ by
      split_ifs
      · exact measurableSet_eq_fun (ha j) (ha k)
      · exact MeasurableSet.univ
  have he : (fun x ↦ stableValue (fun k ↦ a k x) (fallback x)) ⁻¹' s =
      (⋃ k, E k ∩ (a k) ⁻¹' s) ∪ ((⋃ k, E k)ᶜ ∩ fallback ⁻¹' s) := by
    ext x
    by_cases h : ∃ k, stableAt (fun j ↦ a j x) k
    · obtain ⟨k, hk⟩ := h
      have hx : x ∈ ⋃ j, E j := mem_iUnion.mpr ⟨k, hk⟩
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, hx,
        not_true_eq_false, false_and, or_false]
      constructor
      · intro hh
        exact ⟨k, hk, (stableValue_eq hk) ▸ hh⟩
      · rintro ⟨j, hj, hg⟩
        rw [stableValue_eq hj]
        exact hg
    · have hx : x ∉ ⋃ j, E j := fun hh ↦ h (mem_iUnion.mp hh)
      have hy : x ∉ ⋃ j, E j ∩ (a j) ⁻¹' s := fun hh ↦
        hx (mem_iUnion.mpr ((mem_iUnion.mp hh).imp fun _ hj ↦ hj.1))
      simp only [mem_preimage, stableValue, dite_eq_right h, mem_union, hy, mem_inter_iff,
        mem_compl_iff, hx, not_false_eq_true, true_and, false_or]
  rw [he]
  exact (MeasurableSet.iUnion fun k ↦ (hm k).inter (ha k hs)).union
    ((MeasurableSet.iUnion hm).compl.inter (hf hs))

end DiscreteLimit

variable {N n p q m : ℕ} {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  (hI : HSInstanceAdmission I) (inp : Fin N) (H : ℝ≥0)

private def phaseAt (R : ℕ) : PhaseCode I hI inp H (R : ℝ≥0) :=
  Classical.choice exists_phaseCode

/-- Jointly Borel continuation on all input states, using eventual agreement
of the localized native paths on each compact time interval. -/
def physicalReplay (r : ℝ≥0) (enter : Option (Fin N)) (x : St N n p q)
    (z : ℝ) (w : WienerBank m) : PhasePath H N n p q :=
  stableValue (fun k ↦ radiusReplay (phaseAt hI inp H k) hI.pause_positive r enter x z w)
    (ContinuousMap.const _ x)

theorem measurable_physicalReplay {X : Type*} [MeasurableSpace X] {r : X → ℝ≥0}
    {enter : X → Option (Fin N)} {x : X → St N n p q} {z : X → ℝ}
    {w : X → WienerBank m} (hr : Measurable r) (he : Measurable enter)
    (hx : Measurable x) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun u ↦ physicalReplay hI inp H (r u) (enter u) (x u) (z u) (w u)) := by
  apply measurable_stableValue
  · exact fun k ↦ measurable_radiusReplay (phaseAt hI inp H k) hI.pause_positive hr he hx hz hw
  · exact ContinuousMap.measurable_iff_eval.mpr fun _ ↦ hx

section Actual
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
  {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  (E : NExp hB N n p q) (hmem : E.observed.member () = I)
  (floor : A674GeneralNoise.FloorOnly E)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (command : Ω → unitInterval) (hz : Measurable[F 0] command)
  (hin : ∀ t ω, E.observed.input t ω () =
    A1017BlankCoding.choiceInput inp I.sensed (command ω))

include hmem floor hnull hz hin in
theorem physicalReplay_original (enter : Ω → Option (Fin N)) (he : Measurable[F 0] enter)
    (hpulse : ∀ ω i, E.observed.pulseRemaining () ω i =
      if enter ω = some i then E.observed.release () ω true else 0) :
    (fun ω ↦ physicalReplay hI inp H (E.observed.release () ω true) (enter ω)
      (E.observed.path () 0 ω) (command ω) (originalDrivers μ B ω)) =ᵐ[μ]
      pathOn H (E.observed.path ()) (E.observed.continuous ()) := by
  have ha (j : ℕ) := radiusReplay_original (phaseAt hI inp H j) hI.pause_positive
    E hmem floor hnull command hz hin enter he hpulse
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  let P := pathOn H (E.observed.path ()) (E.observed.continuous ()) ω
  let a (k : ℕ) := radiusReplay (phaseAt hI inp H k) hI.pause_positive
    (E.observed.release () ω true) (enter ω) (E.observed.path () 0 ω)
    (command ω) (originalDrivers μ B ω)
  obtain ⟨k, hk⟩ := exists_nat_gt ‖P‖
  have hbound (j : ℕ) (hj : k ≤ j) : a j = P := by
    apply hω j
    intro t ht
    have he : P (phaseTime H t) = E.observed.path () t ω := by
      change E.observed.path () ((phaseTime H t : HorizonTime (H : ℝ)) : ℝ).toNNReal ω = _
      rw [phaseTime_toNNReal ht]
    rw [← he]
    push_cast
    exact ((P.norm_coe_le_norm _).trans_lt hk).trans_le (by exact_mod_cast hj)
  change stableValue a _ = P
  have hg : stableAt a k := fun j hj ↦ (hbound j hj).trans (hbound k le_rfl).symm
  exact (stableValue_eq hg).trans (hbound k le_rfl)

end Actual
end
end MindFormal.A1553NativeStopping

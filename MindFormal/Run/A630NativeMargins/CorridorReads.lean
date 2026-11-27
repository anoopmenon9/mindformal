import MindFormal.Run.A630NativeMargins.Corridor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeEncounter
open CountableContinuationRepair
open scoped NNReal

theorem guards_error {P n : ℕ} {T Λ : Type*}
    (R : PhysicalNativeReads P n T) (z w : MindState (Fin P) n T Λ)
    (c : Bool) {ex es : ℝ} (hes : 0 ≤ es)
    (hx : ∀ i, |mindActivity z i - mindActivity w i| ≤ ex)
    (hs : ∀ i, |R.scores c (physicalRetract z) i - R.scores c (physicalRetract w) i| ≤ es) :
    ∀ i, |R.guards c (physicalRetract z) i - R.guards c (physicalRetract w) i| ≤
      if c then max ex es else es := by
  intro i
  cases c with
  | false =>
    by_cases ho : R.outputs i = true
    · simpa [PhysicalNativeReads.guards, PhysicalNativeReads.scores, ho,
        sub_sub_sub_cancel_right] using hs i
    · have ho' : R.outputs i = false := Bool.eq_false_iff.mpr ho
      simpa [PhysicalNativeReads.guards, ho'] using hes
  | true =>
    have hm := (abs_max_sub_max_le_abs (mindActivity z i) (mindActivity w i) 0).trans (hx i)
    exact focus_min_error hm (hs i)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {H : ℝ≥0} (C : CorridorBudget E H)

namespace CorridorBudget

def referenceGuard (ω : Ω) (a : A) (c : Bool) (t : ℝ) (i : Fin (N a)) : ℝ :=
  (E.observed.member a).reads.guards c (physicalRetract
    (fun j ↦ (C.reference.path ω).IccExtend H.coe_nonneg t ⟨a, j⟩)) i

def guardError (c : Bool) : ℝ := if c then max C.error (C.scoreError true) else C.scoreError false

theorem guard_distance {ω : Ω} (hω : ω ∈ C.good) (a : A) (c : Bool)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Fin (N a)) :
    |E.observed.nativeGuard H ω a c t i - C.referenceGuard ω a c t i| ≤ C.guardError c := by
  let s : HorizonTime H := ⟨t, ht⟩
  have he : E.observed.nativeGuard H ω a c t i =
      (E.observed.member a).reads.guards c
        (physicalRetract (fun j ↦ groupPath E H ω s ⟨a, j⟩)) i := by
    simp only [ObservedContinuation.nativeGuard, ContinuousMap.coe_IccExtend,
      Set.IccExtend_of_mem _ _ ht]
    have hn : Real.toNNReal t = (⟨t, ht.1⟩ : ℝ≥0) := by
      apply Subtype.ext
      exact Real.coe_toNNReal t ht.1
    simp only [retractPath, processPath, groupPath, productPath, flatten,
      onHorizon, nativePath, ContinuousMap.coe_mk, hn, s]
  have href : C.referenceGuard ω a c t i =
      (E.observed.member a).reads.guards c
        (physicalRetract (fun j ↦ C.reference.path ω s ⟨a, j⟩)) i := by
    simp only [referenceGuard, ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
    rfl
  rw [he, href]
  have hx := (C.good_close hω).1
  have hs : ∀ j, |(E.observed.member a).reads.scores c
      (physicalRetract (fun j ↦ groupPath E H ω s ⟨a, j⟩)) j -
      (E.observed.member a).reads.scores c
        (physicalRetract (fun j ↦ C.reference.path ω s ⟨a, j⟩)) j| ≤ C.scoreError c := by
    cases c
    · exact fun j ↦ (C.good_close hω).2.2.1 s ⟨a, j⟩
    · exact fun j ↦ (C.good_close hω).2.2.2 s ⟨a, j⟩
  convert guards_error (E.observed.member a).reads _ _ c (C.scoreError_nonneg c)
    (fun j ↦ hx s ⟨a, j⟩) hs i using 1
  cases c <;> rfl

end CorridorBudget
end
end MindFormal.A630NativeMargins

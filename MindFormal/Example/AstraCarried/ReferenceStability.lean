import MindFormal.Example.AstraCarried.ReferenceBound
import MindFormal.Example.AstraCarried.SeedReference
import MindFormal.Example.AstraCarried.ProbeCalendar

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- Restart of the constructed reference at its entire carried state.
The native run is never restarted by this comparison identity. -/
theorem reference_continuation (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (H : ℝ≥0) (c : HorizonTime (H : ℝ)) :
    let r : PhysicalState N 1 Unit Unit := ⟨(C.reference P z).state c,
      (physicalGlobal_coordinate_fields (C.reference P z)).2 c c.2.1⟩
    ∀ t : HorizonTime ((H : ℝ)-c),
      (C.reference P z).state (c+t) = ((C.shift c).reference P r).state t := by
  intro r
  let h : ℝ≥0 := ⟨(H : ℝ)-c,sub_nonneg.mpr c.2.2⟩
  let x := referencePath C P z H
  have hx := (referencePath_solution C P z H).shift c
  have hz : x c = r.val := referencePath_eval C P z H c
  have hw : shiftDriver c (0 : C(HorizonTime (H : ℝ), CoholdingExample.State N)) = 0 := by
    ext t j
    change (0 : ℝ)-0 = 0
    ring
  change PhysicalFixedSolution h.coe_nonneg (gainComparison (coefficients N P 1) 0)
    (C.shift c).input (fun _ ↦ 0) (x c) (shiftDriver c 0) (shiftPath c x) at hx
  rw [hz,hw] at hx
  let D := C.shift c
  have hy := referencePath_solution D P r h
  obtain ⟨w,_,hu⟩ := physicalDrift_nonexplosion
    (gainComparison (coefficients N P 1) 0)
    (gainComparison_regular _ (coefficientRegular N P) 0)
    (fun _ ↦ by change (0 : ℝ) ≤ (P.rate : ℝ); exact_mod_cast P.rate_pos.le)
    h.coe_nonneg D.bound.coe_nonneg D.input (fun _ ↦ 0) D.measurable measurable_const
    (fun s _ ↦ D.bounded s) (fun s _ j ↦ D.nonnegative s j)
    (by intro s hs j; simp) r.val r.property 0 rfl (by intro s j l; rfl)
  have he := (hu (shiftPath c x) hx).trans (hu (referencePath D P r h) hy).symm
  intro t
  have ht := congrArg (fun f ↦ f t) he
  change x (shiftTime c t) = referencePath D P r h t at ht
  simpa [x,referencePath_eval,shiftTime,D] using ht

/-- Continuous dependence of the full zero-driver reference, with all
trace coordinates retained. The input here is the read calendar, so its
Lipschitz constant does not grow with the earlier launch amplitude. -/
theorem reference_stability (C : Calendar N) (P : Parameters)
    (a b : PhysicalState N 1 Unit Unit) (H : ℝ≥0) {B R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hyB : ∀ t, ‖referencePath C P b H t‖ ≤ B)
    (hstart : ‖a.val - b.val‖ ≤ δ)
    (hclose : 2 * δ * Real.exp (2 * (fullBoxLipschitz (gainComparison (coefficients N P 1) 1)
      (gainComparison_regular _ (coefficientRegular N P) 1) C.bound (B + R) : ℝ) * H) < R) :
    ∀ t, ‖referencePath C P a H t-referencePath C P b H t‖ < R := by
  let K := fullBoxLipschitz (gainComparison (coefficients N P 1) 1)
    (gainComparison_regular _ (coefficientRegular N P) 1) C.bound (B + R)
  have hh := continuation_corridor H.coe_nonneg
    (gainComparison (coefficients N P 1) 0) (gainComparison (coefficients N P 1) 0)
    C.input (fun _ ↦ 0) a.val b.val 0 (referencePath C P a H) (referencePath C P b H)
    (referencePath_solution C P a H) (referencePath_solution C P b H) K
    hR hδ (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl)
    (fun t ↦ gainComparison_lipschitz (coefficients N P 1) (coefficientRegular N P)
      (show (0 : ℝ) ≤ 0 from le_rfl) (by norm_num) (C.input t) 0 (C.bounded t)
      (fun i ↦ C.nonnegative t i) (by intro i; simp))
    hyB hstart (by intro t; simp) (fun _ ↦ 0) intervalIntegrable_const
    (by intro t; simp) (by intro t; simp) (by simpa only [add_zero] using hclose)
  exact fun t ↦ (hh t).2

theorem reference_value_zero_global (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (hz : ∀ i b a, mindValue z.val i b a = 0)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) (b : Fin 1) (a : Unit) :
    mindValue ((C.reference P z).state t) i b a = 0 := by
  simpa only [referencePath_eval] using
    reference_value_zero C P z hz ⟨t,ht⟩ ⟨t,ht,le_rfl⟩ i b a

end
end MindFormal.AstraCarried

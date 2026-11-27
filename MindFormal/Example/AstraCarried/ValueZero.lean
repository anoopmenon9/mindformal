import MindFormal.Example.AstraCarried.ReferenceWindow
import MindFormal.Tools.DiagonalReflection

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

def keepNonvalue : CoordinateIndex (Fin N) 1 Unit Unit → ℝ
  | .inr (.inr (.inl _)) => 0
  | _ => 1

def eraseValue : CoholdingExample.State N →L[ℝ] CoholdingExample.State N :=
  diagonalMap keepNonvalue

theorem eraseValue_drift (P : Parameters) (u : Fin N → ℝ)
    (s : CoholdingExample.State N) :
    assembledDrift (gainComparison (coefficients N P 1) 0) u 0 (eraseValue s) =
      eraseValue (assembledDrift (gainComparison (coefficients N P 1) 0) u 0 s) := by
  ext c
  rcases c with ij | (i | (iba | il))
  · simp [assembledDrift, gainComparison, eraseValue, keepNonvalue]
  · have hi : assembledInputs (gainComparison (coefficients N P 1) 0) u 0 (eraseValue s) =
        assembledInputs (gainComparison (coefficients N P 1) 0) u 0 s := by
      funext j
      simp [assembledInputs, rawInput, gainComparison,
        CoholdingExample.coefficients_transform, CoholdingExample.coefficients_drive,
        CoholdingExample.coefficients_residue, mindRelation, mindActivity, eraseValue, keepNonvalue]
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, eraseValue,
      diagonalMap_apply, keepNonvalue, one_mul, mindActivity] at hi ⊢
    rw [hi]
  · simp [assembledDrift, gainComparison, CoholdingExample.coefficients_response,
      assembledResidual, CoholdingExample.coefficients_reward, mindValue, eraseValue, keepNonvalue]
  · simp [assembledDrift, gainComparison, mindActivity, mindTrace, eraseValue, keepNonvalue]

/-- Zero is the solution of the complete homogeneous III equation. This
is proved by uniqueness of the full reflected equation, rather than by
removing the value coordinates from the state. -/
theorem reference_value_zero (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (hz : ∀ i b a, mindValue z.val i b a = 0)
    (H : ℝ≥0) (t : HorizonTime (H : ℝ)) (i : Fin N) (b : Fin 1) (a : Unit) :
    mindValue (referencePath C P z H t) i b a = 0 := by
  let x := referencePath C P z H
  let D := (eraseValue : CoholdingExample.State N →L[ℝ] CoholdingExample.State N)
  let dc : C(CoholdingExample.State N, CoholdingExample.State N) := ⟨D, D.continuous⟩
  let y := dc.comp x
  let d := gainComparison (coefficients N P 1) 0
  let f := fun s ↦ assembledDrift d (C.input s) 0 (x.IccExtend H.coe_nonneg s)
  have hcomm (s : ℝ) : assembledDrift d (C.input s) 0 (y.IccExtend H.coe_nonneg s) =
      D (f s) := eraseValue_drift P _ _
  have hzD : D z.val = z.val := by
    ext c
    rcases c with ij | (j | (⟨j,b,a⟩ | jl))
    · simp [D, eraseValue, keepNonvalue]
    · simp [D, eraseValue, keepNonvalue]
    · change 0 * _ = mindValue z.val j b a
      rw [hz, zero_mul]
    · simp [D, eraseValue, keepNonvalue]
  have hx := referencePath_solution C P z H
  obtain ⟨hfi, hfe⟩ := hx.2.2
  have hgi : IntervalIntegrable (fun s ↦ D (f s)) volume 0 (H : ℝ) :=
    ⟨D.integrable_comp hfi.1, D.integrable_comp hfi.2⟩
  have hforce : forcingInput H.coe_nonneg (fun s ↦ D (f s)) hgi z.val 0 =
      dc.comp (forcingInput H.coe_nonneg f hfi z.val 0) := by
    ext s c
    have his := hfi.mono_set (by
      rw [uIcc_of_le s.2.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl s.2.2)
    have hi := D.intervalIntegral_comp_comm his
    change (z.val + (∫ r in (0 : ℝ)..(s : ℝ), D (f r)) + 0) c =
      D (z.val + (∫ r in (0 : ℝ)..(s : ℝ), f r) + 0) c
    rw [hi, add_zero, add_zero, map_add, hzD]
  have hmask (c : CoordinateIndex (Fin N) 1 Unit Unit) (hc : mindFloor c = true) :
      keepNonvalue c = 1 := by
    rcases c with ij | (j | (iba | jl)) <;> simp_all [mindFloor, keepNonvalue]
  have hye : reflectedForcing H.coe_nonneg mindFloor (fun s ↦ D (f s)) hgi z.val 0 = y := by
    ext s c
    change productReflection mindFloor
      (forcingInput H.coe_nonneg (fun r ↦ D (f r)) hgi z.val 0) s c = y s c
    rw [hforce]
    have hh := congrFun (productReflection_diagonal keepNonvalue mindFloor hmask
      (forcingInput H.coe_nonneg f hfi z.val 0) s) c
    change productReflection mindFloor (dc.comp (forcingInput H.coe_nonneg f hfi z.val 0)) s c =
      D (productReflection mindFloor (forcingInput H.coe_nonneg f hfi z.val 0) s) c at hh
    rw [hh]
    change D (reflectedForcing H.coe_nonneg mindFloor f hfi z.val 0 s) c = D (x s) c
    rw [hfe]
  have hy : PhysicalFixedSolution H.coe_nonneg d C.input (fun _ ↦ 0) z.val 0 y := by
    refine ⟨?_, ?_, ?_⟩
    · change D (x _) = z.val
      rw [hx.1, hzD]
    · intro s
      constructor
      · intro j
        change 1 * mindActivity (x s) j ≥ 0
        simpa only [one_mul] using (hx.2.1 s).1 j
      · intro j l
        change 1 * mindTrace (x s) j l ≥ 0
        simpa only [one_mul] using (hx.2.1 s).2 j l
    · simp_rw [hcomm]
      exact ⟨hgi, hye⟩
  obtain ⟨w, _, hu⟩ := physicalDrift_nonexplosion d
    (gainComparison_regular _ (coefficientRegular N P) 0)
    (fun _ ↦ by change (0 : ℝ) ≤ (P.rate : ℝ); exact_mod_cast P.rate_pos.le)
    H.coe_nonneg C.bound.coe_nonneg C.input (fun _ ↦ 0) C.measurable measurable_const
    (fun s _ ↦ C.bounded s) (fun s _ j ↦ C.nonnegative s j)
    (by intro s hs j; simp) z.val z.property 0 rfl (by intro s j l; rfl)
  have he : y = x := (hu y hy).trans (hu x hx).symm
  have hec := congrArg (fun p ↦ p t (.inr (.inr (.inl (i,b,a))))) he
  change 0 * mindValue (x t) i b a = mindValue (x t) i b a at hec
  simpa using hec.symm

end
end MindFormal.AstraCarried

import MindFormal.Example.Coholding.SourceResidualData
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: the finite algebra connecting the complete 05.25 quadratic
reference to the proposed remainder expressions. No native pulse is supplied:
q ranges over every binary (indeed every [0,1]-valued) focus vector. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def sourceInput (joint : Bool) (ε : ℝ) : Fin 3 → ℝ :=
  ![ε-ε^2, if joint then ε else 0, 0]

def sourceDrive (joint : Bool) (ε : ℝ) (q : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  sourceInput joint ε i+ε^2*q i

def rawReferenceInput (joint : Bool) (ε t : ℝ) (q : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  sourceDrive joint ε q i+
    ∑ j, mindRelation (approximate joint ε t) i j*mindActivity (approximate joint ε t) j

def referencePool (joint : Bool) (ε t : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  1+∑ i, rawReferenceInput joint ε t q i

/-- Full polynomial defect numerator. Active-target coordinates are
multiplied by the complete pool; the single arm's two inactive branches
are checked separately before using this numerator as a drift residual. -/
def residualNumerator (joint : Bool) (ε t : ℝ) (q : Fin 3 → ℝ) : State := fun c ↦
  match c with
  | .inl (i,j) => velocity joint ε t c-
      ((1/2)*mindTrace (approximate joint ε t) j ()*
          (sourceDrive joint ε q i-
            ∑ l, mindRelation (approximate joint ε t) i l*mindActivity (approximate joint ε t) l)+
        (1/2)*mindActivity (approximate joint ε t) i*
          (mindTrace (approximate joint ε t) j ()-mindRelation (approximate joint ε t) i j))
  | .inr (.inl i) => if joint = true ∨ i = 0 then
      (velocity joint ε t c+mindActivity (approximate joint ε t) i+ε/6)*
          referencePool joint ε t q-rawReferenceInput joint ε t q i
    else velocity joint ε t c
  | .inr (.inr (.inl (i,_,_))) => velocity joint ε t c-
      mindTrace (approximate joint ε t) i ()*
        (sourceInput joint ε 0+sourceInput joint ε 1+
          ∑ j, (mindActivity (approximate joint ε t) j-
            2*mindTrace (approximate joint ε t) j ())*mindValue (approximate joint ε t) j 0 ())
  | .inr (.inr (.inr (i,_))) => velocity joint ε t c-
      (mindActivity (approximate joint ε t) i-mindTrace (approximate joint ε t) i ())

set_option maxHeartbeats 4000000 in
-- Checking all eighteen rational identities expands the two complete writers.
/-- Every emitted rational remainder is checked against all complete
writers and all three focus coordinates. This exact identity is the trust
boundary for the finite coefficient generator. -/
theorem residual_factorization (joint : Bool) (ε s : ℝ) (q : Fin 3 → ℝ) (c : Coord) :
    residualNumerator joint ε (ε*s) q c =
      ε^2*(residualE joint c).eval ![ε,s,q 0,q 1,q 2] := by
  fin_cases c <;> cases joint <;>
    norm_num [residualNumerator,sourceInput,sourceDrive,rawReferenceInput,referencePool,
      mindActivity,mindRelation,mindTrace,mindValue,approximate,velocity,
      coefficient0,coefficient1,coefficient2,reval,Fin.sum_univ_succ,residualE,
      singleLink00RemainderE,singleLink01RemainderE,singleLink10RemainderE,
      singleLink20RemainderE,singleActivity0RemainderE,singleTrace0RemainderE,
      singleValue0RemainderE,jointLink00RemainderE,jointLink02RemainderE,
      jointLink10RemainderE,jointLink12RemainderE,jointLink20RemainderE,
      jointLink22RemainderE,jointActivity0RemainderE,jointActivity1RemainderE,
      jointActivity2RemainderE,jointTrace0RemainderE,jointTrace2RemainderE,
      jointValue0RemainderE,jointValue2RemainderE,RExpr.eval] <;> ring

/-- The polynomial residual numerator is uniformly O(epsilon squared)
on the whole short-time window, including every possible native focus.
The constant is deliberately loose and is fully computed in the kernel. -/
theorem residual_numerator_bound (joint : Bool) {ε s : ℝ}
    (hε : 0 ≤ ε) (he : ε ≤ 1/1000000) (hs : s ∈ Icc (0 : ℝ) 40)
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (c : Coord) :
    |residualNumerator joint ε (ε*s) q c| ≤ 1000000*ε^2 := by
  have hin : RExpr.InBox residualBox ![ε,s,q 0,q 1,q 2] := by
    intro j
    fin_cases j <;> simp only [residualBox,Fin.zero_eta,Fin.isValue,
      ↓reduceIte,Matrix.cons_val_zero]
    · norm_num at ⊢; exact ⟨hε,he⟩
    · norm_num at ⊢; exact hs
    · norm_num at ⊢; exact hq 0
    · norm_num at ⊢; exact hq 1
    · norm_num at ⊢; exact hq 2
  have hc := residual_enclosure_check joint c
  have hr := (RExpr.bound_sound residualBox (residualE joint c) hc.1).1 _ hin
  have hh := RExpr.abs_le_mag hr
  change |(residualE joint c).eval ![ε,s,q 0,q 1,q 2]| ≤
    (((residualE joint c).bound residualBox).mag : ℝ) at hh
  have hsize : (((residualE joint c).bound residualBox).mag : ℝ) ≤ 1000000 := by
    exact_mod_cast hc.2
  rw [residual_factorization,abs_mul,abs_of_nonneg (sq_nonneg ε)]
  nlinarith [mul_le_mul_of_nonneg_left (hh.trans hsize) (sq_nonneg ε)]

end
end MindFormal.CoholdingSource

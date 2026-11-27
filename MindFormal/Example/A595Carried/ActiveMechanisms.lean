import MindFormal.Example.A595Carried.ActiveReferenceBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Both terms in the actual relation write are nonzero at cue onset. -/
theorem initial_writers :
    (1/2:ℝ)*mindTrace initial.val 0 ()*(driveAt 1 initial.val-predictAt 1 initial.val)= -1/8 ∧
    (1/2:ℝ)*mindActivity initial.val 1*(mindTrace initial.val 0 ()-mindRelation initial.val 1 0)= -3/16 := by
  norm_num [initial,mindTrace,mindActivity,mindRelation,driveAt,predictAt,Fin.sum_univ_succ]

theorem coordinate_derivative (c : Coord) :
    HasDerivWithinAt (fun t ↦ referencePath t c) (field initial.val c) (Ici 0) 0 := by
  have h := (ContinuousLinearMap.proj c).hasFDerivAt.comp_hasDerivWithinAt 0
    (reference_derivative ⟨le_rfl,by norm_num [horizon]⟩)
  rw [reference_initial] at h
  convert! h using 1

def surpriseSlope (b : Fin 2) : ℝ := ∑ j : Fin 3,(
  (field initial.val (.inr (.inl j))-2*field initial.val (.inr (.inr (.inr (j,())))))*
      mindValue initial.val j b ()+
    (mindActivity initial.val j-2*mindTrace initial.val j ()) *
      field initial.val (.inr (.inr (.inl (j,b,())))))

theorem surprise_derivative (b : Fin 2) :
    HasDerivWithinAt (fun t ↦ surpriseAt b (referencePath t)) (surpriseSlope b) (Ici 0) 0 := by
  have h (j : Fin 3) :=
    ((coordinate_derivative (.inr (.inl j))).sub
      ((coordinate_derivative (.inr (.inr (.inr (j,()))))).const_mul 2)).mul
      (coordinate_derivative (.inr (.inr (.inl (j,b,())))))
  have hh := HasDerivWithinAt.sum (u:=Finset.univ) (fun j _ ↦ h j)
  have hhh := hh.const_add (if b=0 then (2:ℝ) else 1)
  simpa only [surpriseAt,surpriseSlope,Pi.sub_apply,Pi.mul_apply,Finset.sum_apply,
    reference_initial,mindActivity,mindTrace,mindValue]
    using hhh

theorem surpriseSlope_eq (b : Fin 2) :
    surpriseSlope b=(if b=0 then (1/10:ℝ) else 1/20)*(-3/20-1155/8117)-
      (383/200)*((1/4:ℝ)^2+(1/10:ℝ)^2+(1/2:ℝ)^2) := by
  fin_cases b <;>
    norm_num [surpriseSlope,field,targetAt,normalizedTarget,pool,driveAt,predictAt,
      surpriseAt,before,focus,initial,mindActivity,mindTrace,mindValue,mindRelation,
      Saturation.magnitude,Saturation.ratio,Fin.sum_univ_succ]

theorem surpriseSlope_negative (b : Fin 2) : surpriseSlope b<0 := by
  rw [surpriseSlope_eq]
  fin_cases b <;> norm_num

def gainSlope : ℝ := (1/(1+1149/400)^2)*(surpriseSlope 0+surpriseSlope 1)

/-- The original surprise-dependent gain changes immediately along the
solved full reference; nonconstancy is not merely a property of a primitive. -/
theorem gain_derivative :
    HasDerivWithinAt (fun t ↦ gainAt (referencePath t)) gainSlope (Ici 0) 0 := by
  have ha (b : Fin 2) : HasDerivWithinAt
      (fun t ↦ |surpriseAt b (referencePath t)|) (surpriseSlope b) (Ici 0) 0 := by
    have hp : 0<surpriseAt b (referencePath 0) := by
      rw [reference_initial]
      fin_cases b <;> norm_num [surpriseAt,initial,mindActivity,mindTrace,mindValue,Fin.sum_univ_succ]
    convert! (hasDerivAt_abs_pos hp).comp_hasDerivWithinAt 0 (surprise_derivative b) using 1
    simp only [one_mul]
  have h := ((Saturation.ratio_deriv
    (add_nonneg (abs_nonneg (surpriseAt 0 (referencePath 0)))
      (abs_nonneg (surpriseAt 1 (referencePath 0))))).comp_hasDerivWithinAt 0
        ((ha 0).add (ha 1))).const_add 1
  convert h using 1
  · rfl
  · norm_num [gainSlope,reference_initial,surpriseAt,initial,mindActivity,mindTrace,mindValue,
      Fin.sum_univ_succ]

theorem gainSlope_negative : gainSlope<0 := by
  exact mul_neg_of_pos_of_neg (by norm_num) (add_neg (surpriseSlope_negative 0) (surpriseSlope_negative 1))

/-- Every value coordinate has a strictly positive initial velocity;
activity, traces and the entire link bank remain solver coordinates. -/
theorem initial_values (i : Fin 3) (b : Fin 2) :
    field initial.val (.inr (.inr (.inl (i,b,()))))=(383/200)*mindTrace initial.val i () ∧
      0<field initial.val (.inr (.inr (.inl (i,b,())))) := by
  fin_cases i <;> fin_cases b <;>
    norm_num [field,surpriseAt,initial,mindTrace,mindActivity,mindValue,Fin.sum_univ_succ]

end
end MindFormal.A595Carried.Active

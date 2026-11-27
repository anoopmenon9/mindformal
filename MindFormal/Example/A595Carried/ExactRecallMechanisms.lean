import MindFormal.Example.A595Carried.ExactRecallBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ExactRecall
noncomputable section
open Set
open scoped NNReal Topology BigOperators

theorem initial_surprise (high : Bool) (b : Fin 2) :
    Active.surpriseAt b (initial high).val=if b=0 then 2 else 1 := by
  simp [Active.surpriseAt,initial,Recall.preparation,Recall.initial,mindValue]

theorem initial_value_writes (high : Bool) :
    (∀ b : Fin 2,Active.field (initial high).val (.inr (.inr (.inl (0,b,()))))=1/2) ∧
    (∀ b : Fin 2,Active.field (initial high).val (.inr (.inr (.inl (2,b,()))))=1) ∧
    (Active.field (initial true).val (.inl (1,0))= -7/32) := by
  simp only [Active.field,initial_surprise]
  norm_num [initial,Recall.preparation,Recall.initial,mindTrace,mindActivity,
    Active.gainAt,Active.bracketAt,Active.driveAt,Active.predictAt,mindRelation,
    Active.surpriseAt,mindValue,Saturation.magnitude,Saturation.ratio,Fin.sum_univ_succ]

theorem coordinate_derivative (high : Bool) (c : Coord) :
    HasDerivWithinAt (fun t ↦ referencePath high t c)
      (Active.field (initial high).val c) (Ici 0) 0 := by
  let P : State →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have h := P.hasFDerivAt.comp_hasDerivWithinAt 0
    (reference_derivative high (t:=0) ⟨le_rfl,by norm_num [horizon]⟩)
  simpa only [P,ContinuousLinearMap.proj_apply,reference_initial,Function.comp_def] using h

theorem surprise_derivative (high : Bool) (b : Fin 2) :
    HasDerivWithinAt (fun t ↦ Active.surpriseAt b (referencePath high t))
      (-5/8) (Ici 0) 0 := by
  have hterm (i : Fin 3) :=
    ((coordinate_derivative high (.inr (.inl i))).sub
      ((coordinate_derivative high (.inr (.inr (.inr (i,()))))).const_mul 2)).mul
        (coordinate_derivative high (.inr (.inr (.inl (i,b,())))))
  have hsum := HasDerivWithinAt.sum (u:=Finset.univ) (fun i _ ↦ hterm i)
  have h := hsum.const_add (if b=0 then (2:ℝ) else 1)
  convert h using 1
  · funext t
    rfl
  · fin_cases b <;>
      norm_num [reference_initial,initial,Recall.preparation,Recall.initial,Active.field,Active.surpriseAt,
        mindActivity,mindTrace,mindValue,Fin.sum_univ_succ]

/-- The printed nonzero gain derivative is derived along the full solved
reference, retaining D4 in the represented forecast. -/
theorem gain_derivative (high : Bool) :
    HasDerivWithinAt (fun t ↦ Active.gainAt (referencePath high t))
      (-5/64) (Ici 0) 0 := by
  have ha (b : Fin 2) : 0< Active.surpriseAt b (referencePath high 0) := by
    rw [reference_initial,initial_surprise]
    split_ifs <;> norm_num
  have habs (b : Fin 2) := (hasDerivAt_abs_pos (ha b)).comp_hasDerivWithinAt 0
    (surprise_derivative high b)
  have hs := (habs 0).add (habs 1)
  have hden : (1:ℝ)+(|Active.surpriseAt 0 (referencePath high 0)|+
      |Active.surpriseAt 1 (referencePath high 0)|)≠0 := by
    rw [reference_initial,initial_surprise,initial_surprise]
    norm_num
  have hd := (hasDerivWithinAt_const (0:ℝ) (Ici (0:ℝ)) (1:ℝ)).add hs
  have h := (hs.div hd hden).const_add 1
  convert h using 1
  · funext t
    rfl
  · norm_num [Pi.add_apply,Function.comp_apply,reference_initial,initial_surprise]

end
end MindFormal.A595Carried.ExactRecall

import MindFormal.Example.A595Carried.ExactRecallReference

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ExactRecall
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def targetCoordinate : Coord → Bool
  | .inl (i,_) => decide (i=1)
  | .inr (.inl i) => decide (i=1)
  | .inr (.inr (.inl (i,_,_))) => decide (i=1)
  | .inr (.inr (.inr (i,_))) => decide (i=1)

def targetPart : State →L[ℝ] State := ContinuousLinearMap.pi fun c ↦
  if targetCoordinate c then ContinuousLinearMap.proj c else 0

theorem targetPart_apply (s : State) (c : Coord) :
    targetPart s c=if targetCoordinate c then s c else 0 := by
  simp [targetPart]
  split_ifs <;> rfl

theorem targetPart_norm (s : State) : ‖targetPart s‖≤‖s‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
  intro c
  rw [Real.norm_eq_abs,targetPart_apply]
  split_ifs
  · exact norm_le_pi_norm s c
  · simp

def eraseTarget (s : State) : State := s-targetPart s

theorem eraseTarget_apply (s : State) (c : Coord) :
    eraseTarget s c=if targetCoordinate c then 0 else s c := by
  simp only [eraseTarget,Pi.sub_apply,targetPart_apply]
  split_ifs <;> simp

theorem eraseTarget_box (s : State) (hs : s∈Active.box) : eraseTarget s∈Active.box := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    change eraseTarget s (.inr (.inl i))∈Icc (0:ℝ) 1
    rw [eraseTarget_apply]
    by_cases h : i=1
    · simp [targetCoordinate,h]
    · simpa [targetCoordinate,h,mindActivity] using hs.1 i
  · intro i
    change eraseTarget s (.inr (.inr (.inr (i,()))))∈Icc (0:ℝ) 1
    rw [eraseTarget_apply]
    by_cases h : i=1
    · simp [targetCoordinate,h]
    · simpa [targetCoordinate,h,mindTrace] using hs.2.1 i
  · intro i j
    change |eraseTarget s (.inl (i,j))|≤5
    rw [eraseTarget_apply]
    by_cases h : i=1
    · simp [targetCoordinate,h]
    · simpa [targetCoordinate,h,mindRelation] using hs.2.2.1 i j
  · intro i b
    change |eraseTarget s (.inr (.inr (.inl (i,b,()))))|≤1
    rw [eraseTarget_apply]
    by_cases h : i=1
    · simp [targetCoordinate,h]
    · simpa [targetCoordinate,h,mindValue] using hs.2.2.2 i b

/-- The entire target face is invariant for the complete field. Other
contents, rows and values remain unconstrained and continue moving. -/
theorem erased_field (s : State) : targetPart (Active.field (eraseTarget s))=0 := by
  funext c
  rw [targetPart_apply]
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,τ⟩ | ⟨i,l⟩))
  all_goals by_cases h : i=1
  all_goals try {simp [targetCoordinate,h]; done}
  all_goals subst i
  · simp [targetCoordinate,Active.field,Active.bracketAt,Active.driveAt,Active.predictAt,
      mindActivity,mindTrace,mindRelation,eraseTarget_apply]
  · norm_num [targetCoordinate,Active.field,Active.targetAt,normalizedTarget,pool,
      Active.driveAt,Active.predictAt,mindActivity,mindRelation,eraseTarget_apply]
  · simp [targetCoordinate,Active.field,mindTrace,eraseTarget_apply]
  · simp [targetCoordinate,Active.field,mindActivity,mindTrace,eraseTarget_apply]

theorem target_field_bound (s : State) (hs : s∈Active.box) :
    ‖targetPart (Active.field s)‖≤410*‖targetPart s‖ := by
  have hl := Active.field_lipschitz s hs (eraseTarget s) (eraseTarget_box s hs)
  have hp := targetPart_norm (Active.field s-Active.field (eraseTarget s))
  rw [map_sub,erased_field,sub_zero] at hp
  have he : s-eraseTarget s=targetPart s := by simp [eraseTarget]
  rw [he] at hl
  exact hp.trans hl

theorem weak_target_face {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    targetPart (referencePath false t)=0 := by
  have hz : targetPart (referencePath false 0)=0 := by
    rw [reference_initial]
    funext c
    rw [targetPart_apply]
    rcases c with ⟨i,j⟩ | (i | (⟨i,b,τ⟩ | ⟨i,l⟩)) <;>
      by_cases h : i=1 <;> simp [targetCoordinate,h,initial,Recall.preparation,Recall.initial]
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:=fun t ↦ targetPart (referencePath false t))
    (f':=fun t ↦ targetPart (Active.field (referencePath false t)))
    (δ:=0) (K:=410) (ε:=0) (a:=0) (b:=horizon)
    (targetPart.continuous.comp ((reference false).path.IccExtend
      horizon.coe_nonneg).continuous).continuousOn
    (fun t hu ↦ targetPart.hasFDerivAt.comp_hasDerivWithinAt t (reference_derivative false hu))
    (by rw [hz,norm_zero])
    (fun t hu ↦ by
      have h := target_field_bound (referencePath false t) (reference_box false ⟨hu.1,hu.2.le⟩)
      simpa only [add_zero] using h)
  have h := hb t ht
  simpa only [gronwallBound_ε0,zero_mul,norm_le_zero_iff] using h

theorem weak_activity_zero {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    mindActivity (referencePath false t) 1=0 := by
  have h := congrFun (weak_target_face ht) (.inr (.inl 1))
  simpa [targetPart_apply,targetCoordinate,mindActivity] using h

end
end MindFormal.A595Carried.ExactRecall

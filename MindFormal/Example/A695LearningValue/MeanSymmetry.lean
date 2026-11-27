import MindFormal.Example.A695LearningValue.MeanEvents

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory A595Carried RetellingSeparation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem input_permuted (h k : FiniteActionHistory (Fin 4))
    (hk : historyPermuted swap h k) (t : ℝ) (i : Fin 4) :
    input (t,actionPast t k) i=input (t,actionPast t h) (swap i) := by
  have hh := hk 0
  by_cases ht : (h.val 0).1 < t
  · cases he : (h.val 0).2 with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        norm_num [input,actionPast,hh,he,ht,swap,Equiv.swap_apply_def]
    | inr u =>
      cases u
      fin_cases i <;> norm_num [input,actionPast,hh,he,ht,swap,Equiv.swap_apply_def]
  · fin_cases i <;>
      norm_num [input,actionPast,hh,ht,emptyActionSlot,swap,Equiv.swap_apply_def]

theorem outputs_permuted (noise : ℝ) (i : Fin 4) :
    (mind noise).reads.outputs i=(mind noise).reads.outputs (swap i) := by
  fin_cases i <;>
    norm_num [mind,A595Carried.Source.withGain,ValueFamily.withDrive,
      RationalMind.toInstance,data,Concept.data,A630GameLearning.Source.data,
      swap,Equiv.swap_apply_def]

theorem guard_permuted (noise : ℝ) (c : Bool) (X : PhysicalState 4 2 Unit Unit)
    (i : Fin 4) :
    (mind noise).reads.guards c (physicalPermute swap X) i=
      (mind noise).reads.guards c X (swap i) := by
  cases c
  · change (if (mind noise).reads.outputs i then _ else _) = _
    rw [outputs_permuted]
    rfl
  · rfl

theorem score_permuted (noise : ℝ) (c : Bool) (X : PhysicalState 4 2 Unit Unit)
    (i : Fin 4) :
    (mind noise).reads.scores c (physicalPermute swap X) i=
      (mind noise).reads.scores c X (swap i) := by cases c <;> rfl

theorem source_permuted (noise : ℝ) (z : Sources → ℝ) :
    (fun c ↦ if traceRow c then 0 else
      noise*z (swapSources (A630GameLearning.Source.originalSource c)))=
      ContentPermutation.state swap (fun c ↦ if traceRow c then 0 else
        noise*z (A630GameLearning.Source.originalSource c)) := by
  funext c
  rcases c with ij | (i | (ib | il)) <;> rfl

variable {Ω : Type*} [MeasurableSpace Ω]

def oppositeGround (B : EquationGround Ω Sources) := permutedGround B swapSources

theorem native_swapped {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (hH : (H : ℝ) < 1 / 5) :
    ∀ᵐ ω ∂B.μ, ∀ t ∈ Icc 0 (H : ℝ),
      (native hn (oppositeGround B) hB true ω).state t=
        ContentPermutation.state swap ((native hn B hB false ω).state t) := by
  filter_upwards [native_fields hn B hB false,
    native_fields hn (oppositeGround B) hB true] with ω hD hE t ht
  let R := native hn B hB false ω
  let S := native hn (oppositeGround B) hB true ω
  let D := R.toFinite H
  let E := S.toFinite H
  have hdriver (s : HorizonTime (H : ℝ)) :
      E.driver s=ContentPermutation.state swap (D.driver s) := by
    change S.driver ⟨s,s.property.1⟩=ContentPermutation.state swap (R.driver ⟨s,s.property.1⟩)
    have hr : R.driver ⟨s,s.property.1⟩ = (fun c ↦ if traceRow c then 0 else
        noise * B.brownian (A630GameLearning.Source.originalSource c)
          ⟨s,s.property.1⟩ ω) := funext (hD.1 _)
    rw [hr]
    funext c
    rw [hE.1]
    exact congrFun (source_permuted noise (fun j ↦ B.brownian j ⟨s,s.property.1⟩ ω)) c
  have hinput (h k : ClockHistories 4) (hk : ∀ c,historyPermuted swap (h c).val (k c).val)
      (s : ℝ) (_hs : s ∈ Icc 0 (H : ℝ)) (i : Fin 4) :
      E.world.input (k false).val s i=D.world.input (h false).val s (swap i) := by
    change S.read (max s 0) (actionPast (max s 0) (k false).val) i=
      R.read (max s 0) (actionPast (max s 0) (h false).val) (swap i)
    rw [hE.2,hD.2]
    exact input_permuted _ _ (hk false) _ i
  have hreward (h k : ClockHistories 4) (hk : ∀ c,historyPermuted swap (h c).val (k c).val)
      (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) :
      D.data.reward (E.world.input (k false).val s)=
        D.data.reward (D.world.input (h false).val s) := by
    funext b
    change (mind noise).drift.reward _ b=(mind noise).drift.reward _ b
    rw [native_reward,native_reward]
    have h2 := hinput h k hk s hs 2
    have h3 := hinput h k hk s hs 3
    norm_num [swap,Equiv.swap_apply_def] at h2 h3
    split_ifs <;> assumption
  have hwin (c : Bool) (m : ℕ) (s : ℝ) (i : Fin 4)
      (he : ((D.observe D.coupledPath c).search m).event=some (s,i)) :
      ∀ j,j ≠ i → 0 ≤ D.guard c (D.coupledPath.IccExtend D.horizon_nonneg s) j →
        D.score c (D.coupledPath.IccExtend D.horizon_nonneg s) j <
          D.score c (D.coupledPath.IccExtend D.horizon_nonneg s) i := by
    have hfirst : ((D.observe D.coupledPath c).search 0).event=some (0,winner false) := by
      exact (physicalGlobal_native_event R H c 0).symm.trans
        (first_mark hn B hB false c ω H H.coe_nonneg)
    by_cases hm : m=0
    · subst m
      have hp := Option.some.inj (he.symm.trans hfirst)
      have hs0 := congrArg Prod.fst hp
      have hi0 := congrArg Prod.snd hp
      dsimp only at hs0 hi0
      subst s
      subst i
      intro j hj hq
      change 0 ≤ R.reads.guards c (D.coupledPath.IccExtend H.coe_nonneg 0) j at hq
      rw [← physicalGlobal_realPath_eq R H 0 ⟨le_rfl,H.coe_nonneg⟩] at hq
      have hz : R.realPath 0=start false := by apply Subtype.ext;exact native_zero hn B hB false ω
      rw [hz] at hq
      exact ((not_le_of_gt ((initial_read noise false c).2 j hj)) hq).elim
    · have hlo := native_event_time_lower (D.observe D.coupledPath c) m s i he
      have hhi := ((D.observe D.coupledPath c).search m).attained s i he |>.2.1
      have hp : 1 ≤ D.pause c := by
        change 1 ≤ (mind noise).pause c
        cases c <;> norm_num [mind,A595Carried.Source.withGain,ValueFamily.withDrive,
          RationalMind.toInstance,data,Concept.data]
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hmp : 1 ≤ (m:ℝ)*D.pause c :=
        by simpa only [one_mul] using mul_le_mul hm1 hp (by norm_num) (by positivity)
      exact False.elim (by linarith)
  have he := coupled_permutation D E swap rfl start_swapped hdriver rfl
    (guard_permuted noise) (score_permuted noise) hinput hreward hwin
  have hR := (physicalGlobal_realPath_eq R H t ht).trans
    (Set.IccExtend_val H.coe_nonneg D.coupledPath ⟨t,ht⟩)
  have hS := (physicalGlobal_realPath_eq S H t ht).trans
    (Set.IccExtend_val H.coe_nonneg E.coupledPath ⟨t,ht⟩)
  have hp := congrArg (fun p ↦ (p (⟨t,ht⟩ : HorizonTime (H : ℝ))).val) he
  change (S.realPath t).val=ContentPermutation.state swap (R.realPath t).val
  rw [hR,hS]
  exact hp

end
end MindFormal.A695LearningValue.NativeMean

import MindFormal.Example.A695LearningValue.PriceNativeWorld

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def trainingTrace (priced : Bool) (i : Fin 7) : ℝ :=
  expConv 1 0 (fun t ↦ prepActivity true priced 0 t i) 8

theorem trainingTrace_bounds (priced : Bool) (i : Fin 7) :
    trainingTrace priced i ∈ Icc (0 : ℝ) 1 := by
  have hh := expConv_bounds (ν := (1:ℝ)) (x₀ := 0) (M := 1) (by norm_num)
    (by norm_num : (0 : ℝ)≤8) le_rfl
    ((prepActivity_smooth true priced 0 i).continuous.intervalIntegrable 0 8)
    (fun t _ ↦ (prepActivity_bounds true priced 0 t i).1)
    (fun t _ ↦ (prepActivity_bounds true priced 0 t i).2)
  exact ⟨hh.1,by simpa [trainingTrace] using hh.2⟩

def commonPrepPath (information priced : Bool) (s : ℝ)
    (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ) :
    ControlledPath (slowDrift information s) 8 where
  start := ⟨0,by constructor <;> intros <;> exact le_rfl⟩
  input := input true priced 0
  mode := fun _ ↦ heldMode none
  input_measurable := input_measurable true priced 0
  mode_measurable := measurable_const
  input_nonnegative := fun t _ i ↦ (input_bounds true priced 0 t i).1
  mode_binary := by intros; simp [heldMode]
  input_bound := ⟨1,by norm_num,fun t _ ↦ input_norm true priced 0 t⟩
  path := ⟨fun t ↦ prepState true priced 0 W v t,
    (continuous_pi fun c ↦ (prepState_smooth true priced 0 W v c).continuous).comp
      continuous_subtype_val⟩
  initial := prepState_zero true priced 0 W v
  physical := fun t ↦ prepState_physical true priced 0 W v t.property.1

theorem commonPrep_extend (information priced : Bool) (s : ℝ)
    (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (8 : ℝ)) :
    (commonPrepPath information priced s W v).path.IccExtend (by norm_num) t=
      prepState true priced 0 W v t :=
  Set.IccExtend_val (by norm_num) (commonPrepPath information priced s W v).path ⟨t,ht⟩

theorem commonPrep_endpoint (information priced : Bool) (v : Fin 2 → ℝ) :
    prepState true priced 0 (fun i j ↦ if information then 0 else limitingRow priced i j) v 8=
      pulseState information priced 0 v (trainingTrace priced) 0 := by
  have hp (a : ℝ) (ha : a+1 ≤ 8) : smoothPulse a 8=0 := smoothPulse_right (by linarith)
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,u⟩ | ⟨i,l⟩))
  · simp [prepState,pulseState,Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ)≤8),
      Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ)≤8-4)]
  · simp [prepState,prepActivity,pulseState,queryActivity,pulseLevel_initial,
      hp 1 (by norm_num),hp 3 (by norm_num),hp 5 (by norm_num)]
  · simp [prepState,pulseState,
      Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ)≤8-1)]
  · simp [prepState,pulseState,trainingTrace,expConv_zero]

theorem commonPrep_control (information priced : Bool) (s : ℝ)
    (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ) :
    ∃ p : Sources → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (8 : ℝ))),
      (∀ j, Continuous (DeterministicBrownianShift.Joint.primitive 8 p j)) ∧
      (∀ j, DeterministicBrownianShift.Joint.primitive 8 p j 0=0) ∧
      ∀ t : HorizonTime (8 : ℝ),
        fullLoading (Λ := Unit) (ContinuousLinearEquiv.refl ℝ (Sources → ℝ))
          (fun j ↦ DeterministicBrownianShift.Joint.primitive 8 p j ⟨t,t.property.1⟩) =
            (commonPrepPath information priced s W v).requiredDriver
              (slow_regular_real information s) t := by
  apply (commonPrepPath information priced s W v).energy_control (slow_regular_real information s)
    (prepState true priced 0 W v) (fun _ ↦ rfl) (prepState_smooth true priced 0 W v)
    (ContinuousLinearEquiv.refl ℝ (Sources → ℝ))
  intro i l
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh := (expConv_hasDerivAt_continuous
    (prepActivity_smooth true priced 0 i).continuous 1 0 t).deriv
  change deriv (expConv 1 0 (fun s ↦ prepActivity true priced 0 s i)) t=_
  rw [hh]
  unfold learningForcing
  rw [commonPrep_extend information priced s W v ⟨ht.1.le,ht.2⟩]
  change 1*_=(drift information).rate l*_
  rw [native_rate]
  rfl

end
end MindFormal.A695LearningValue.Price

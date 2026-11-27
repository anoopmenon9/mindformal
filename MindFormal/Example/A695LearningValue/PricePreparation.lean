import MindFormal.Example.A695LearningValue.PriceWorld
import MindFormal.Run.A695LearningValue.ControlledEnergy
import MindFormal.Run.A695LearningValue.ControlledQuiet
import MindFormal.Tools.A695LearningValue.SmoothControls

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def fineSeed (i j : Fin 7) : ℝ :=
  if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) ∨ (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) then 1/10 else 0

/-- Two fine-pair pulses, a common coholding pulse, then the feature
pulse entering the declared read. These are support paths, not imposed
native activities. Their complete residual is paid below. -/
def prepActivity (information priced : Bool) (view : Fin 2) (t : ℝ) (i : Fin 7) : ℝ :=
  ((if i=0 ∨ i=2 then smoothPulse 1 t else 0)+
    (if i=1 ∨ i=3 then smoothPulse 3 t else 0)+
    (if activeContent priced i then smoothPulse 5 t else 0))/5+
      Real.smoothTransition (t-7)*queryActivity information view i

theorem prepActivity_smooth (information priced : Bool) (view : Fin 2) (i : Fin 7) :
    ContDiff ℝ 1 (fun t ↦ prepActivity information priced view t i) := by
  unfold prepActivity smoothPulse
  split_ifs <;> fun_prop

theorem prepActivity_bounds (information priced : Bool) (view : Fin 2) (t : ℝ) (i : Fin 7) :
    prepActivity information priced view t i ∈ Icc (0 : ℝ) 1 := by
  have hp1 := smoothPulse_bounds 1 t
  have hp3 := smoothPulse_bounds 3 t
  have hp5 := smoothPulse_bounds 5 t
  have h0 := Real.smoothTransition.nonneg (t-7)
  have h1 := Real.smoothTransition.le_one (t-7)
  unfold prepActivity queryActivity
  split_ifs <;> constructor <;> nlinarith [hp1.1,hp1.2,hp3.1,hp3.2,hp5.1,hp5.2]

def prepState (information priced : Bool) (view : Fin 2) (W : Fin 7 → Fin 7 → ℝ)
    (v : Fin 2 → ℝ) (t : ℝ) : State
  | .inl (i,j) => fineSeed i j*Real.smoothTransition t+
      (W i j-fineSeed i j)*Real.smoothTransition (t-4)
  | .inr (.inl i) => prepActivity information priced view t i
  | .inr (.inr (.inl (i,b,_))) => if i=hub then v b*Real.smoothTransition (t-1) else 0
  | .inr (.inr (.inr (i,_))) =>
      expConv 1 0 (fun s ↦ prepActivity information priced view s i) t

theorem prepState_smooth (information priced : Bool) (view : Fin 2)
    (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ) (c : Coord) :
    ContDiff ℝ 1 (fun t ↦ prepState information priced view W v t c) := by
  rcases c with ij | (i | (⟨i,b,u⟩ | ⟨i,l⟩))
  · exact (contDiff_const.mul Real.smoothTransition.contDiff).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  · exact prepActivity_smooth information priced view i
  · dsimp [prepState]
    split_ifs
    · exact contDiff_const.mul
        (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
    · exact contDiff_const
  · exact expConv_contDiff_one (prepActivity_smooth information priced view i).continuous 1 0

theorem prepState_zero (information priced : Bool) (view : Fin 2)
    (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ) :
    prepState information priced view W v 0=0 := by
  have hp (a : ℝ) (ha : 1/4 ≤ a) : smoothPulse a 0=0 := smoothPulse_left (by linarith)
  funext c
  rcases c with ij | (i | (iba | il))
  all_goals simp [prepState,prepActivity,expConv_zero,hp 1 (by norm_num),
    hp 3 (by norm_num),hp 5 (by norm_num)]

theorem prepState_physical (information priced : Bool) (view : Fin 2)
    (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    PhysicalMindState (prepState information priced view W v t) := by
  refine ⟨fun i ↦ (prepActivity_bounds information priced view t i).1,fun i l ↦ ?_⟩
  exact (expConv_bounds (ν := (1 : ℝ)) (x₀ := 0) (M := 1) (by norm_num)
    ht le_rfl ((prepActivity_smooth information priced view i).continuous.intervalIntegrable 0 t)
    (fun s _ ↦ (prepActivity_bounds information priced view s i).1)
    (fun s _ ↦ (prepActivity_bounds information priced view s i).2)).1

def prepPath (information priced : Bool) (view : Fin 2)
    (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ) : ControlledPath (drift information) 8 where
  start := ⟨0,by constructor <;> intros <;> exact le_rfl⟩
  input := input information priced view
  mode := fun _ ↦ heldMode none
  input_measurable := input_measurable information priced view
  mode_measurable := measurable_const
  input_nonnegative := fun t _ i ↦ (input_bounds information priced view t i).1
  mode_binary := by intros; simp [heldMode]
  input_bound := ⟨1,by norm_num,fun t _ ↦ input_norm information priced view t⟩
  path := ⟨fun t ↦ prepState information priced view W v t,
    (continuous_pi fun c ↦ (prepState_smooth information priced view W v c).continuous).comp
      continuous_subtype_val⟩
  initial := prepState_zero information priced view W v
  physical := fun t ↦ prepState_physical information priced view W v t.property.1

theorem prepPath_extend (information priced : Bool) (view : Fin 2)
    (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (8 : ℝ)) :
    (prepPath information priced view W v).path.IccExtend (by norm_num) t =
      prepState information priced view W v t :=
  Set.IccExtend_val (by norm_num) (prepPath information priced view W v).path ⟨t,ht⟩

/-- Finite-energy original-source control of the complete preparation.
D4 is solved rather than controlled. The residual subtracts both II terms,
all III elements and the bounded positive value drive. -/
theorem prep_control (information priced : Bool) (view : Fin 2)
    (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ) :
    ∃ p : Sources → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (8 : ℝ))),
      (∀ j, Continuous (DeterministicBrownianShift.Joint.primitive 8 p j)) ∧
      (∀ j, DeterministicBrownianShift.Joint.primitive 8 p j 0=0) ∧
      ∀ t : HorizonTime (8 : ℝ),
        fullLoading (Λ := Unit) (ContinuousLinearEquiv.refl ℝ (Sources → ℝ))
          (fun j ↦ DeterministicBrownianShift.Joint.primitive 8 p j ⟨t,t.property.1⟩) =
            (prepPath information priced view W v).requiredDriver (regular information) t := by
  apply (prepPath information priced view W v).energy_control (regular information)
    (prepState information priced view W v) (fun _ ↦ rfl)
    (prepState_smooth information priced view W v)
    (ContinuousLinearEquiv.refl ℝ (Sources → ℝ))
  intro i l
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh := (expConv_hasDerivAt_continuous
    (prepActivity_smooth information priced view i).continuous 1 0 t).deriv
  change deriv (expConv 1 0 (fun s ↦ prepActivity information priced view s i)) t = _
  rw [hh]
  unfold learningForcing
  rw [prepPath_extend information priced view W v ⟨ht.1.le,ht.2⟩]
  change 1 * _ = (drift information).rate l * _
  rw [native_rate]
  rfl

end
end MindFormal.A695LearningValue.Price

import MindFormal.Example.A695LearningValue.PricePulse
import MindFormal.Run.A695LearningValue.UniformCorridor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem pulseState_smooth (information priced : Bool) (view : Fin 2)
    (v : Fin 2 → ℝ) (r : Fin 7 → ℝ) (c : Coord) :
    ContDiff ℝ 1 (fun t ↦ pulseState information priced view v r t c) := by
  rcases c with ij | (i | (iba | ⟨i,l⟩))
  · exact contDiff_const
  · change ContDiff ℝ 1 (fun t ↦ if information then (0:ℝ)
      else if i=f view then pulseLevel t else 0)
    unfold pulseLevel
    split_ifs <;> fun_prop
  · exact contDiff_const
  · apply expConv_contDiff_one
    unfold pulseLevel
    split_ifs <;> fun_prop

theorem pulseState_physical (information priced : Bool) (view : Fin 2)
    (v : Fin 2 → ℝ) (r : Fin 7 → ℝ) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc 0 pulseLength) :
    PhysicalMindState (pulseState information priced view v r t) := by
  have hx (s : ℝ) (hs : s ∈ Icc 0 t) (i : Fin 7) :
      (if information then 0 else if i=f view then pulseLevel s else 0) ∈ Icc (0:ℝ) 1 := by
    have hh := pulseLevel_bounds ⟨hs.1,hs.2.trans ht.2⟩
    split_ifs <;> constructor <;> linarith [hh.1,hh.2]
  refine ⟨fun i ↦ (hx t ⟨ht.1,le_rfl⟩ i).1,fun i l ↦ ?_⟩
  have hc : Continuous (fun s ↦ if information then (0:ℝ)
      else if i=f view then pulseLevel s else 0) := by
    unfold pulseLevel
    split_ifs <;> fun_prop
  exact (expConv_bounds (ν := (1:ℝ)) (x₀ := r i) (M := 1) (by norm_num) ht.1
    (hr i).1 (hc.intervalIntegrable 0 t)
    (fun s hs ↦ (hx s hs i).1) (fun s hs ↦ (hx s hs i).2)).1

def pulseReceived (information priced : Bool) (view : Fin 2) (t : ℝ) : Fin 7 → ℝ :=
  pulseInput information priced view (min (max (pulseLevel t) 0) (1/5))

theorem pulseReceived_eq (information priced : Bool) (view : Fin 2)
    {t : ℝ} (ht : t ∈ Icc 0 pulseLength) :
    pulseReceived information priced view t=pulseInput information priced view (pulseLevel t) := by
  unfold pulseReceived
  rw [max_eq_left (pulseLevel_bounds ht).1,min_eq_left (pulseLevel_bounds ht).2]

theorem pulseReceived_measurable (information priced : Bool) (view : Fin 2) :
    Measurable (pulseReceived information priced view) := by
  apply Measurable.of_eval
  intro i
  unfold pulseReceived pulseInput pulseLevel
  split_ifs <;> fun_prop

theorem pulseReceived_bounds (information priced : Bool) (view : Fin 2) (t : ℝ)
    (i : Fin 7) : pulseReceived information priced view t i ∈ Icc (0:ℝ) 20 :=
  pulseInput_bounds information priced view
    ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩ i

def pulsePath (information priced : Bool) (view : Fin 2) (s : ℝ)
    (v : Fin 2 → ℝ) (r : Fin 7 → ℝ) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) :
    ControlledPath (slowDrift information s) ⟨pulseLength,pulseLength_positive.le⟩ where
  start := ⟨pulseState information priced view v r 0,
    pulseState_physical information priced view v r hr ⟨le_rfl,pulseLength_positive.le⟩⟩
  input := pulseReceived information priced view
  mode := fun _ ↦ heldMode none
  input_measurable := pulseReceived_measurable information priced view
  mode_measurable := measurable_const
  input_nonnegative := fun t _ i ↦ (pulseReceived_bounds information priced view t i).1
  mode_binary := by intros; simp [heldMode]
  input_bound := ⟨20,by norm_num,fun t _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    (fun i ↦ by simpa only [Real.norm_eq_abs,
      abs_of_nonneg (pulseReceived_bounds information priced view t i).1] using
        (pulseReceived_bounds information priced view t i).2)⟩
  path := ⟨fun t ↦ pulseState information priced view v r t,
    (continuous_pi fun c ↦ (pulseState_smooth information priced view v r c).continuous).comp
      continuous_subtype_val⟩
  initial := rfl
  physical t := pulseState_physical information priced view v r hr t.property

theorem pulseState_derivative (information priced : Bool) (view : Fin 2)
    (v : Fin 2 → ℝ) (r : Fin 7 → ℝ) {t : ℝ} (ht : t ∈ Icc 0 pulseLength) :
    HasDerivAt (pulseState information priced view v r)
      (assembledDrift (slowDrift information 0) (pulseReceived information priced view t)
        (heldMode none) (pulseState information priced view v r t)) t := by
  apply hasDerivAt_pi.mpr
  intro c
  rcases c with ij | (i | (iba | ⟨i,l⟩))
  · simpa [assembledDrift,slowDrift,pulseState] using
      (hasDerivAt_const t (if information then (0:ℝ) else limitingRow priced ij.1 ij.2))
  · have he := ((((hasDerivAt_id t).neg).exp).const_sub 1).const_mul (9/10:ℝ)
    rw [pulseReceived_eq information priced view ht]
    change HasDerivAt _ ((drift information).activity.ν *
      (target information (pulseInput information priced view (pulseLevel t))
        (pulseState information priced view v r t) i - _)) t
    rw [pulse_targets information priced view v r ht,native_nu]
    simp only [pulseState,mindActivity,one_mul]
    cases information
    · by_cases hi : i=f view
      · simp only [Bool.false_eq_true,ite_false,hi,ite_true]
        convert he using 1
        · rfl
        · simp only [pulseLevel,Pi.neg_apply,id_eq]
          ring
      · simpa only [Bool.false_eq_true,ite_false,hi,sub_self] using hasDerivAt_const t (0:ℝ)
    · simpa only [ite_true,sub_self] using hasDerivAt_const t (0:ℝ)
  · simpa [assembledDrift,slowDrift,pulseState] using
      (hasDerivAt_const t (if iba.1=hub then v iba.2.1 else 0))
  · have hc : Continuous (fun t ↦ if information then (0:ℝ)
        else if i=f view then pulseLevel t else 0) := by
      unfold pulseLevel
      split_ifs <;> fun_prop
    have he := expConv_hasDerivAt_continuous hc 1 (r i) t
    change HasDerivAt (expConv 1 (r i) (fun t ↦ if information then (0:ℝ)
        else if i=f view then pulseLevel t else 0))
      ((drift information).rate l*((if information then (0:ℝ)
        else if i=f view then pulseLevel t else 0)-
          expConv 1 (r i) (fun t ↦ if information then (0:ℝ)
            else if i=f view then pulseLevel t else 0) t)) t
    rw [native_rate]
    exact he

end
end MindFormal.A695LearningValue.Price

import MindFormal.Example.ResponsiveSearch.PreCrossing
import MindFormal.Example.ResponsiveSearch.SmoothBranch
import MindFormal.Run.RestartedExcursion
import MindFormal.Run.A705SupportPrograms.SmoothFlow

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Paragraph 7's deterministic-reply example before its first attention pause: the actual
driver is `χ` times the original ground paths on the eighteen noisy rows, and on any window with
the cue-only input, the native `j` focus and positive activities, the run solves the smooth
pre-crossing integral equation coordinatewise. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory ResponsiveSearch
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- SR15's constant noise matrix: amplitude `χ` on every activity, relation and value row. -/
def constNoise (χ : ℝ) (a : ℚ) : ConstantInstanceNoise (mind χ a) :=
  ⟨fun c j ↦ χ * (data a).loading c j, fun _ ↦ rfl⟩

/-- The eighteen noisy rows. -/
def noisy : Coord → ℝ
  | .inr (.inr (.inr _)) => 0
  | _ => 1

/-- The original ground paths, loaded on the noisy rows. -/
def groundPath (G : EquationGround Ω Coord) (ω : Ω) (t : ℝ) : Coord → ℝ :=
  fun c ↦ noisy c * G.brownian c t.toNNReal ω

theorem sum_indicator {α : Type} [Fintype α] [DecidableEq α] (χ : ℝ) (c : α) (f : α → ℝ) :
    ∑ x, χ * (((if x = c then 1 else 0 : ℚ)) : ℝ) * f x = χ * f c := by
  rw [Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp

theorem loaded_sum (χ : ℝ) (a : ℚ) (B : Coord → ℝ) (c : Coord) :
    ∑ j, χ * (data a).loading c j * B j = χ * (noisy c * B c) := by
  rcases c with ⟨i, j⟩ | (i | (⟨i, b, u⟩ | ⟨i, l⟩))
  · simp only [data, Fintype.sum_sum_type, noisy]
    convert sum_indicator χ (i, j) (fun x ↦ B (.inl x)) using 1 <;> simp
  · simp only [data, Fintype.sum_sum_type, noisy]
    convert sum_indicator χ i (fun x ↦ B (.inr (.inl x))) using 1 <;> simp
  · simp only [data, Fintype.sum_sum_type, noisy]
    convert sum_indicator χ (i, b, u) (fun x ↦ B (.inr (.inr (.inl x)))) using 1 <;> simp
  · simp [data, noisy]

/-- The actual driver is `χ` times the loaded original ground paths, on one full-measure event
through the horizon. -/
theorem driver_eq (χ : ℝ) (hχ : 0 < χ) (a : ℚ) (xj : ℝ) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (W : ConstructedWorld (mind χ a) G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ c,
      ((experiment χ hχ a xj G hG W).supportHistory ω).driver t.toNNReal c = χ * groundPath G ω t c := by
  let E := experiment χ hχ a xj G hG W
  filter_upwards [E.ownPath_constant (constNoise χ a), physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
    with ω h1 hg t ht0 ht1 c
  change (E.own.data.toPhysicalNoiseData.globalData ω).driver t.toNNReal c = _
  rw [E.own_driver_eq hg, h1 t.toNNReal (by
    change t.toNNReal ≤ (1 : ℝ≥0)
    exact Real.toNNReal_le_one.mpr ht1) c]
  unfold loadedSum constNoise groundPath
  exact loaded_sum χ a (fun j ↦ G.brownian j t.toNNReal ω) c

/-- The smooth pre-crossing integral equation, coordinatewise, on a window with the cue-only
input, the native `j` focus and positive activities. -/
theorem prefix_eq (R : PhysicalGlobalData 3 2 Unit Unit) (χ : ℝ) (a : ℚ) (hdata : R.data = (mind χ a).drift)
    {t : ℝ} (ht0 : 0 ≤ t) (hin : ∀ s ∈ Icc 0 t, R.input s = presentation 0)
    (hp : ∀ s ∈ Icc 0 t, R.pulse s = ![0, 1, 0])
    (hpos : ∀ s ∈ Icc 0 t, ∀ i, 0 < mindActivity (R.state s) i) (c : Coord) :
    R.state t c = R.state 0 c + (∫ s in (0 : ℝ)..t, preDrift (R.state s) c) + R.driver t.toNNReal c := by
  have hdrift (s : ℝ) (hs : s ∈ Icc 0 t) :
      assembledDrift R.data (R.input s) (R.pulse s) (R.state s) c = preDrift (R.state s) c := by
    rw [hdata, hin s hs, hp s hs]
    exact congrFun (preDrift_eq χ a (R.state s) (R.realPath s).property) c
  have hcongr : (∫ s in (0 : ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s) (R.state s) c) =
      ∫ s in (0 : ℝ)..t, preDrift (R.state s) c := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht0] at hs
    exact hdrift s hs
  have hd0 : R.driver (0 : ℝ).toNNReal c = 0 := by
    rw [Real.toNNReal_zero, R.driver_zero]; rfl
  rcases c with ⟨i, j⟩ | (i | (ibu | il))
  · have h := physicalGlobal_increment R (.inl (i, j)) rfl le_rfl ht0
    rw [hcongr, hd0] at h
    linarith
  · have h := R.activity_increment i le_rfl ht0
    have hrefl := physicalGlobal_reflection_field R i
    have hpush : R.realPush t i = R.realPush 0 i := (hrefl.2.2.2 0 t le_rfl ht0 (fun s hs ↦ hpos s hs i)).symm
    change mindActivity (R.state t) i - mindActivity (R.state 0) i =
      (∫ s in (0 : ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inr (.inl i))) +
        (R.driver t.toNNReal (.inr (.inl i)) - R.driver (0 : ℝ).toNNReal (.inr (.inl i))) +
        (R.realPush t i - R.realPush 0 i) at h
    rw [hcongr, hd0, hpush, sub_self, add_zero] at h
    change mindActivity (R.state t) i = mindActivity (R.state 0) i + _ + _
    linarith
  · have h := physicalGlobal_increment R (.inr (.inr (.inl ibu))) rfl le_rfl ht0
    rw [hcongr, hd0] at h
    linarith
  · have h := physicalGlobal_increment R (.inr (.inr (.inr il))) rfl le_rfl ht0
    rw [hcongr, hd0] at h
    linarith

end
end MindFormal.A705SupportPrograms.Return

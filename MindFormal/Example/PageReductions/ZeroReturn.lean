import MindFormal.Tools.ContinuousLevelHit
import MindFormal.Tools.BrownianReflectionPrinciple
set_option linter.style.header false

/-! The causal exact-zero preparation stop of R3, and its deterministic
opposite-barrier implication. This is a stopping rule, never a state reset. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def firstZero (Z : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (_ : Unit) ↦ -|Z t ω|) (fun _ ↦ a)

omit mΩ in
theorem firstZero_le_iff {Z : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ Z t ω)) (a T : ℝ≥0) :
    firstZero Z a ω ≤ T ↔ ∃ t ≤ T, a ≤ t ∧ Z t ω = 0 := by
  have he := nativeTime_le_iff (G := fun t ω (_ : Unit) ↦ -|Z t ω|)
    (σ := fun _ ↦ (a : WithTop ℝ≥0)) (fun _ ↦ hc.abs.neg) T
  simpa only [firstZero,WithTop.coe_le_coe,exists_const,neg_nonneg,
    abs_nonpos_iff] using he

omit mΩ in
theorem firstZero_ge {Z : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ Z t ω)) (a : ℝ≥0) : (a : WithTop ℝ≥0) ≤ firstZero Z a ω := by
  cases he : firstZero Z a ω with
  | top => exact le_top
  | coe t =>
    obtain ⟨r,hrt,har,_⟩ := (firstZero_le_iff hc a t).mp he.le
    exact WithTop.coe_le_coe.mpr (har.trans hrt)

theorem firstZero_stopping {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : StronglyAdapted ℱ Z) (hc : ∀ ω, Continuous (fun t ↦ Z t ω)) (a : ℝ≥0) :
    IsStoppingTime ℱ (firstZero Z a) :=
  isStoppingTime_nativeTime (G := fun t ω (_ : Unit) ↦ -|Z t ω|)
    (fun _ t ↦ by
      let : MeasurableSpace Ω := ℱ t
      exact (hZ t).norm.neg)
    (fun ω _ ↦ (hc ω).abs.neg)
    (isStoppingTime_const ℱ a)

def cappedZero (Z : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (firstZero Z a ω) ((a+h : ℝ≥0) : WithTop ℝ≥0)).untopD 0

omit mΩ in
theorem coe_cappedZero (Z : ℝ≥0 → Ω → ℝ) (a h : ℝ≥0) (ω : Ω) :
    (cappedZero Z a h ω : WithTop ℝ≥0) = min (firstZero Z a ω) ((a+h : ℝ≥0) : WithTop ℝ≥0) := by
  unfold cappedZero
  induction firstZero Z a ω using WithTop.recTopCoe with
  | top => rw [min_eq_right le_top]; rfl
  | coe t => rw [← WithTop.coe_min]; rfl

omit mΩ in
theorem cappedZero_bounds {Z : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ Z t ω)) (a h : ℝ≥0) :
    a ≤ cappedZero Z a h ω ∧ cappedZero Z a h ω ≤ a+h := by
  constructor
  · apply WithTop.coe_le_coe.mp
    rw [coe_cappedZero]
    exact le_min (firstZero_ge hc a) (WithTop.coe_le_coe.mpr le_self_add)
  · apply WithTop.coe_le_coe.mp
    rw [coe_cappedZero]
    exact min_le_right _ _

theorem cappedZero_stopping {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : StronglyAdapted ℱ Z) (hc : ∀ ω, Continuous (fun t ↦ Z t ω)) (a h : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (cappedZero Z a h ω : WithTop ℝ≥0)) := by
  simp only [coe_cappedZero]
  exact (firstZero_stopping hZ hc a).min_const (a+h)

omit mΩ in
theorem cappedZero_contact {Z : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ Z t ω)) (a h : ℝ≥0)
    (hh : ∃ t ≤ a + h, a ≤ t ∧ Z t ω = 0) : Z (cappedZero Z a h ω) ω = 0 := by
  have hf := (firstZero_le_iff hc a (a+h)).mpr hh
  have he := coe_cappedZero Z a h ω
  rw [min_eq_left hf] at he
  obtain ⟨t,ht,hat,hzt⟩ := (firstZero_le_iff hc a (cappedZero Z a h ω)).mp he.symm.le
  have hrev := (firstZero_le_iff hc a t).mpr ⟨t,le_rfl,hat,hzt⟩
  rw [← he] at hrev
  exact (le_antisymm ht (WithTop.coe_le_coe.mp hrev)) ▸ hzt

/-- Crossing the opposite Brownian barrier forces a zero of the original
drifting scalar, even when the rest of the mind keeps moving. -/
theorem opposite_barrier_zero {a h z v s : ℝ} (hv : 0 ≤ v)
    (hs : 0 < s) (Z B : ℝ → ℝ) (hZ : Continuous Z) (hz : |Z a| ≤ z)
    (hmove : ∀ t ∈ Icc a (a + h), |Z t - Z a - s * (B t - B a)| ≤ v * (t - a))
    (hbar : (0 ≤ Z a ∧ ∃ t ∈ Icc a (a + h), B t - B a ≤ -(z + v * h) / s) ∨
      (Z a ≤ 0 ∧ ∃ t ∈ Icc a (a + h), (z + v * h) / s ≤ B t - B a)) :
    ∃ t ∈ Icc a (a+h), Z t = 0 := by
  rcases hbar with ⟨hza,t,ht,hb⟩ | ⟨hza,t,ht,hb⟩
  · have hbt : s*(B t-B a) ≤ -(z+v*h) := by
      have he := (le_div_iff₀ hs).mp hb
      nlinarith
    have hzt : Z t ≤ 0 := by
      have he := (abs_le.mp (hmove t ht)).2
      have htime := mul_le_mul_of_nonneg_left (show t-a ≤ h by linarith [ht.2]) hv
      linarith [(abs_le.mp hz).2]
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc' ht.1 hZ.continuousOn ⟨hzt,hza⟩
    exact ⟨r,⟨hr.1,hr.2.trans ht.2⟩,he⟩
  · have hbt : z+v*h ≤ s*(B t-B a) := by
      have he := (div_le_iff₀ hs).mp hb
      nlinarith
    have hzt : 0 ≤ Z t := by
      have he := (abs_le.mp (hmove t ht)).1
      have htime := mul_le_mul_of_nonneg_left (show t-a ≤ h by linarith [ht.2]) hv
      linarith [(abs_le.mp hz).1]
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.1 hZ.continuousOn ⟨hza,hzt⟩
    exact ⟨r,⟨hr.1,hr.2.trans ht.2⟩,he⟩

end
end MindFormal.PageReductions.Preparation

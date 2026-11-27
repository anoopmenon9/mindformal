import MindFormal.Chapters.Ch02.ContinuingPressCount
import MindFormal.Run.SupportRecords
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The native count is the finite sum of indicators of the already
constructed measurable retained slots; no new record is introduced. -/
theorem nativePressesIn_eq_sum (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (base press : Fin N) (W : Set ℝ) (ω : Ω) :
    nativePressesIn ((E.supportHistory ω).native H false) base press W =
      ∑ k ∈ Finset.range (1+⌊(H : ℝ)/E.mind.pause false⌋₊),
        if ((E.supportRecord H false k ω).2=Sum.inl base ∨
          (E.supportRecord H false k ω).2=Sum.inl press) ∧
          (E.supportRecord H false k ω).1 ∈ W then 1 else 0 := by
  unfold nativePressesIn
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro k _
  rw [E.support_record_eq]
  cases he : (((E.supportHistory ω).native H false).search k).event with
  | none => simp [emptyActionSlot]
  | some p => rcases p with ⟨t,i⟩; simp

theorem measurable_nativePressesIn (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (base press : Fin N) {W : Set ℝ} (hW : MeasurableSet W) :
    Measurable (fun ω ↦ nativePressesIn ((E.supportHistory ω).native H false) base press W) := by
  have hlabel (i : Fin N) : MeasurableSet ({Sum.inl i} : Set (Fin N ⊕ Unit)) := by
    simpa only [Set.image_singleton] using
      ((measurableSet_singleton i).inl_image :
        MeasurableSet (Sum.inl '' ({i} : Set (Fin N)) : Set (Fin N ⊕ Unit)))
  simp_rw [nativePressesIn_eq_sum]
  apply Finset.measurable_sum
  intro k _
  apply Measurable.ite
  · exact ((E.support_record_measurable H false k).snd (hlabel base)).union
      ((E.support_record_measurable H false k).snd (hlabel press)) |>.inter
        ((E.support_record_measurable H false k).fst hW)
  · exact measurable_const
  · exact measurable_const

/-- The measured ratio generalized to an arbitrary native schedule. The
earlier live instrument is exactly its instance by `live_pressesIn_native`. -/
def nativePressRatio {g f : ℝ → Fin N → ℝ} {H θ : ℝ}
    (S : NativeSchedule g f H θ) (base press : Fin N) (d a D : ℝ) : ℝ :=
  (nativePressesIn S base press (Icc a (a+D)) : ℝ)/
    ((nativePressesIn S base press (Icc a (a+D)) : ℝ)+
      (nativePressesIn S base press (Ico d a) : ℝ))

theorem live_suppressionRatio_native
    {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (C : LiveData Ω N n T Λ J noise) (base press : Fin N) (d a D : ℝ) (ω : Ω) :
    C.suppressionRatio base press d a D ω =
      nativePressRatio (C.schedule ω) base press d a D := by
  simp only [LiveData.suppressionRatio,nativePressRatio,live_pressesIn_native]

theorem nativePressRatio_mem {g f : ℝ → Fin N → ℝ} {H θ : ℝ}
    (S : NativeSchedule g f H θ) (base press : Fin N) (d a D : ℝ) :
    nativePressRatio S base press d a D ∈ Icc (0 : ℝ) 1 := by
  unfold nativePressRatio
  constructor
  · positivity
  · exact div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)

/-- Native records make the defined-ratio group and its bounded read
measurable. Its positive mass and conditional mean estimate are derived
from the two actual counts on the good event. -/
theorem native_press_conditional_mean (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (base press : Fin N) (d a D : ℝ)
    (good : Set Ω) (hg : MeasurableSet good) {ε : ℝ}
    (hε : ε < 1) (hmass : 1-ε ≤ E.ground.μ.real good)
    (npress baseline : ℕ) (hb : 0 < baseline)
    (hcounts : ∀ ω ∈ good,
      nativePressesIn ((E.supportHistory ω).native H false) base press (Ico d a)=baseline ∧
      nativePressesIn ((E.supportHistory ω).native H false) base press (Icc a (a+D))=npress) :
    let defined := {ω | 0 < nativePressesIn ((E.supportHistory ω).native H false)
      base press (Icc a (a+D))+nativePressesIn ((E.supportHistory ω).native H false)
        base press (Ico d a)}
    MeasurableSet defined ∧ 0 < E.ground.μ.real defined ∧
    (npress : ℝ)/(npress+baseline)-ε/(1-ε) ≤
      ∫ ω, nativePressRatio ((E.supportHistory ω).native H false) base press d a D
        ∂cond E.ground.μ defined ∧
    (∫ ω, nativePressRatio ((E.supportHistory ω).native H false) base press d a D
        ∂cond E.ground.μ defined) ≤ (npress : ℝ)/(npress+baseline)+ε/(1-ε) := by
  have := E.ground.probability
  let defined := {ω | 0 < nativePressesIn ((E.supportHistory ω).native H false)
    base press (Icc a (a+D))+nativePressesIn ((E.supportHistory ω).native H false)
      base press (Ico d a)}
  have hL := E.measurable_nativePressesIn H base press (measurableSet_Icc (a := a) (b := a+D))
  have hB := E.measurable_nativePressesIn H base press (measurableSet_Ico (a := d) (b := a))
  have hd : MeasurableSet defined := measurableSet_lt measurable_const (hL.add hB)
  have hsub : good ⊆ defined := by
    intro ω hω
    change 0 < _+_
    rw [(hcounts ω hω).1,(hcounts ω hω).2]
    omega
  have hp : 0 < E.ground.μ.real defined :=
    lt_of_lt_of_le (by linarith : 0 < E.ground.μ.real good) (measureReal_mono hsub)
  have hne : E.ground.μ defined ≠ 0 := by
    intro h
    have hz : E.ground.μ.real defined=0 := by simp [Measure.real,h]
    linarith
  have := cond_isProbabilityMeasure (μ := E.ground.μ) hne
  have hε0 : 0 ≤ ε := by
    have hu : E.ground.μ.real good ≤ 1 := by simp
    linarith
  have hbad : E.ground.μ.real goodᶜ ≤ ε := by
    have ht := probReal_add_probReal_compl (μ := E.ground.μ) hg
    linarith
  have hbadC := live_cond_failure_of_good_subset E.ground.μ defined good hd hg hp hsub hbad
  have hεq : ε ≤ ε/(1-ε) :=
    (le_div_iff₀ (by linarith)).mpr (by nlinarith)
  have hmeas : Measurable (fun ω ↦ nativePressRatio
      ((E.supportHistory ω).native H false) base press d a D) :=
    (measurable_from_nat.comp hL).div
      ((measurable_from_nat.comp hL).add (measurable_from_nat.comp hB))
  have hi : Integrable (fun ω ↦ nativePressRatio
      ((E.supportHistory ω).native H false) base press d a D) (cond E.ground.μ defined) := by
    apply (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (nativePressRatio_mem _ _ _ _ _ _).1]
    exact (nativePressRatio_mem _ _ _ _ _ _).2
  have hr : (npress : ℝ)/(npress+baseline) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)
  have hm := live_bounded_mean (cond E.ground.μ defined) good hg _ hi
    (fun ω ↦ nativePressRatio_mem _ _ _ _ _ _) hr (hbadC.trans hεq) (by
      intro ω hω
      simp only [nativePressRatio,(hcounts ω hω).1,(hcounts ω hω).2])
  exact ⟨hd,hp,hm⟩

end
end MindFormal.StateExperiment

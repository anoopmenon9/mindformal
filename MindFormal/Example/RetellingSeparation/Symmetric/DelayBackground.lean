import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundRaw
import MindFormal.Run.RetellingSeparation.RestartedBounds
import MindFormal.Tools.RetellingSeparation.StrictEnclosure
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

/-- A native-focus prefix derives the zero targets of all twelve other
background contents. No target or activity enclosure is an input. -/
theorem delay_background_raw_negative
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0) :
    ∀ t ∈ Icc (0:ℝ) H, ∀ i, background i →
      backgroundRaw s hs G hG use sourceQuery high ω t i < 0 := by
  rcases eq_or_lt_of_le hH with hzero | _
  · subst H
    intro t ht i hi
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simpa only [ht0] using
      backgroundRaw_initial s hs G hG use sourceQuery high ω i hi
  · have hDH : delay < (horizon:ℝ) := by norm_num [delay,questionLength,epsilon,horizon]
    have hHhor : H ≤ horizon := (hD.trans hDH).le
    let I := {i : Contents // background i}
    have hclose : ∀ t ∈ Icc (0:ℝ) H,
        (∀ u ∈ Icc (0:ℝ) t, ∀ i : I,
          backgroundRaw s hs G hG use sourceQuery high ω u i ≤ 0) →
        ∀ i : I, backgroundRaw s hs G hG use sourceQuery high ω t i < 0 := by
      intro t ht hpre i
      have htarget (k : Contents) (hk : background k) (u : ℝ) (hu : u ∈ Ioc (0:ℝ) t) :
          (ℛ).target k u=0 := by
        apply zero_target_of_raw_nonpos s hs G hG use sourceQuery high ω u k
        rw [← backgroundRaw_eq_actual s hs G hG use sourceQuery high ω hω u
          ⟨hu.1.le,hu.2.trans_lt (ht.2.trans_lt hD)⟩
          (hq u ⟨hu.1.le,hu.2.trans ht.2⟩) k hk]
        exact hpre u ⟨hu.1.le,hu.2⟩ ⟨k,hk⟩
      have hsmall (k : Contents) (hk : k=cue ∨ k=rival ∨ k=promptOne ∨ k=promptTwo) :
          (ℛ).x t k ≤ 8*innovationAllowance := by
        have hkbg : background k := by
          rcases hk with rfl | rfl | rfl | rfl <;>
            norm_num [background,cue,rival,promptOne,promptTwo,event,original,replacement]
        have hk0 : initialActivity k=0 := by
          rcases hk with rfl | rfl | rfl | rfl <;>
            norm_num [initialActivity,cue,rival,promptOne,promptTwo,event,original,
              replacement,acknowledgement]
        have he := zero_target_restart (ℛ) k (a:=0) le_rfl ht.1 allowance_pos.le
          (htarget k hkbg) (fun u hu ↦ hb u.toNNReal
            (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (ht.2.trans hHhor))) _)
        rw [experiment_initial] at he
        change (ℛ).x t k ≤ initialActivity k*_+8*innovationAllowance at he
        simpa only [hk0,zero_mul,zero_add] using he
      have hp := background_prediction_bound s hs G hG use sourceQuery high ω hb t
        ⟨ht.1,ht.2.trans hHhor⟩ i i.property hsmall
      have hd := background_drive_bound s hs G hG use sourceQuery high ω t
        ⟨ht.1,ht.2.trans hHhor⟩ i
      have hnum : (1/100000:ℝ)-1+999/1000+errorBudget < 0 := by
        norm_num [errorBudget,epsilon]
      unfold backgroundRaw
      linarith
    have hc := strict_enclosure
      (fun (i : I) t ↦ backgroundRaw s hs G hG use sourceQuery high ω t i)
      (fun i ↦ backgroundRaw_continuous s hs G hG use sourceQuery high ω i)
      (fun i ↦ backgroundRaw_initial s hs G hG use sourceQuery high ω i i.property) hclose
    intro t ht i hi
    exact hc t ht ⟨i,hi⟩

theorem delay_background_zero_target
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0) :
    ∀ t ∈ Icc (0:ℝ) H, ∀ i, background i → (ℛ).target i t=0 := by
  intro t ht i hi
  apply zero_target_of_raw_nonpos s hs G hG use sourceQuery high ω t i
  rw [← backgroundRaw_eq_actual s hs G hG use sourceQuery high ω hω t
    ⟨ht.1,ht.2.trans_lt hD⟩ (hq t ht) i hi]
  exact (delay_background_raw_negative s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hi).le

end
end MindFormal.RetellingSeparation.Symmetric

import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

open Classical in
/-- First qualification in the closed eligible window, with infinity for
an empty set, including a release after the deadline. -/
def hitTime (f : ℝ → ℝ) (bar release H : ℝ) : WithTop ℝ :=
  if {t | t ∈ Icc release H ∧ bar ≤ f t}.Nonempty then
    ↑(sInf {t | t ∈ Icc release H ∧ bar ≤ f t}) else ⊤

/-- Any qualifying time bounds the infimum from above. -/
theorem hitTime_le {f : ℝ → ℝ} {bar r H t : ℝ}
    (ht : t ∈ Icc r H) (hq : bar ≤ f t) : hitTime f bar r H ≤ (t : WithTop ℝ) := by
  rw [hitTime, ite_eq_left ⟨t,ht,hq⟩, WithTop.coe_le_coe]
  exact csInf_le ⟨r, fun _ h ↦ h.1.1⟩ ⟨ht,hq⟩

/-- A score qualified at eligibility has first hit exactly at eligibility. -/
theorem hitTime_at_release {f : ℝ → ℝ} {bar r H : ℝ} (hr : r ≤ H) (hq : bar ≤ f r) :
    hitTime f bar r H = (r : WithTop ℝ) := by
  rw [hitTime,ite_eq_left ⟨r,⟨le_rfl,hr⟩,hq⟩]
  congr 1
  exact le_antisymm (csInf_le ⟨r,fun _ h ↦ h.1.1⟩ ⟨⟨le_rfl,hr⟩,hq⟩)
    (le_csInf ⟨r,⟨le_rfl,hr⟩,hq⟩ (fun _ h ↦ h.1.1))

/-- Set inclusion reverses the order of the first qualifying times,
including either empty set. No continuity is needed for this bound. -/
theorem hitTime_mono {f g : ℝ → ℝ} {a b r s H : ℝ}
    (sub : ∀ t, t ∈ Icc s H → b ≤ g t → t ∈ Icc r H ∧ a ≤ f t) :
    hitTime f a r H ≤ hitTime g b s H := by
  classical
  by_cases hg : {t | t ∈ Icc s H ∧ b ≤ g t}.Nonempty
  · have hf : {t | t ∈ Icc r H ∧ a ≤ f t}.Nonempty := by
      obtain ⟨t,ht,hq⟩ := hg
      exact ⟨t,sub t ht hq⟩
    rw [hitTime, ite_eq_left hf, hitTime, ite_eq_left hg, WithTop.coe_le_coe]
    exact csInf_le_csInf ⟨r, fun _ h ↦ h.1.1⟩ hg (fun t h ↦ sub t h.1 h.2)
  · simp only [hitTime, ite_eq_right hg, le_top]

/-- A finite bound on a continuous score's infimum supplies an attained
first hit, rather than an assumed crossing at the bound. -/
theorem hitTime_attained {f : ℝ → ℝ} {bar r H U : ℝ} (hf : Continuous f)
    (h : hitTime f bar r H ≤ (U : WithTop ℝ)) :
    ∃ t : ℝ, hitTime f bar r H = (t : WithTop ℝ) ∧ t ∈ Icc r H ∧ bar ≤ f t ∧ t ≤ U := by
  classical
  by_cases hn : {t | t ∈ Icc r H ∧ bar ≤ f t}.Nonempty
  · have hc : IsClosed {t | t ∈ Icc r H ∧ bar ≤ f t} :=
      isClosed_Icc.inter (isClosed_le continuous_const hf)
    have hm := hc.csInf_mem hn ⟨r, fun _ h ↦ h.1.1⟩
    rw [hitTime, ite_eq_left hn] at h ⊢
    exact ⟨_,rfl,hm.1,hm.2,WithTop.coe_le_coe.mp h⟩
  · simp only [hitTime, ite_eq_right hn] at h
    exact ((WithTop.coe_lt_top U).not_ge h).elim

/-- A locked search has no finite candidate hit. -/
theorem hitTime_after {f : ℝ → ℝ} {bar r H : ℝ} (h : H < r) :
    hitTime f bar r H = ⊤ := by
  apply ite_eq_right
  rintro ⟨t,ht,_⟩
  exact h.not_ge (ht.1.trans ht.2)

/-- A uniform score enclosure and a bracket on the actual release give
both infimum inequalities, without excluding empty sets or late starts. -/
theorem hitTime_sandwich {f f₀ : ℝ → ℝ} {bar e rlo r rhi H : ℝ}
    (hr : r ∈ Icc rlo rhi)
    (enc : ∀ t ∈ Icc rlo H, |f t - f₀ t| ≤ e) :
    hitTime f₀ (bar - e) rlo H ≤ hitTime f bar r H ∧
      hitTime f bar r H ≤ hitTime f₀ (bar + e) rhi H := by
  constructor
  · apply hitTime_mono
    intro t ht hq
    have ht' : t ∈ Icc rlo H := ⟨hr.1.trans ht.1,ht.2⟩
    exact ⟨ht',by linarith [(abs_le.mp (enc t ht')).2]⟩
  · apply hitTime_mono
    intro t ht hq
    have ht' : t ∈ Icc rlo H := ⟨hr.1.trans (hr.2.trans ht.1),ht.2⟩
    exact ⟨⟨hr.2.trans ht.1,ht.2⟩,by linarith [(abs_le.mp (enc t ht')).1]⟩

/-- When qualification is exactly a time cutoff, eligibility takes its
maximum with that cutoff; censoring after the deadline gives infinity. -/
theorem hitTime_of_cutoff {f : ℝ → ℝ} {bar r H a : ℝ}
    (qual : ∀ t ∈ Icc r H, bar ≤ f t ↔ a ≤ t) :
    hitTime f bar r H = if max r a ≤ H then ↑(max r a) else ⊤ := by
  classical
  by_cases h : max r a ≤ H
  · have hm : max r a ∈ {t | t ∈ Icc r H ∧ bar ≤ f t} :=
      ⟨⟨le_max_left _ _,h⟩,(qual _ ⟨le_max_left _ _,h⟩).mpr (le_max_right _ _)⟩
    rw [ite_eq_left h,hitTime,ite_eq_left ⟨_,hm⟩]
    congr 1
    apply le_antisymm (csInf_le ⟨r,fun _ ht ↦ ht.1.1⟩ hm)
    apply le_csInf ⟨_,hm⟩
    intro t ht
    exact max_le ht.1.1 ((qual t ht.1).mp ht.2)
  · rw [ite_eq_right h,hitTime,ite_eq_right]
    rintro ⟨t,ht,hq⟩
    exact h ((max_le ht.1 ((qual t ht).mp hq)).trans ht.2)

end
end MindFormal

import MindFormal.Tools.LocalizedReflectedODE
set_option linter.style.header false

/-!
02.12: local existence and the exit alternative for continuous additive
reflected equations with LocalDriftOn. The cutoff is used only until its
first contact with the selected radius. Constant-amplitude stochastic class.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

/-- 02.12, constant-amplitude localization geometry. On H>=0, a finite
continuous vector path starting strictly inside radius R and attaining norm
at least R has a first contact T>0 with that sphere, and stays in the closed
ball through T. This uses continuity and compactness, not a drift estimate. -/
theorem continuousPath_first_exit {H R : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (x : C(HorizonTime H, I → ℝ))
    (hx0 : ‖x ⟨0, le_rfl, hH⟩‖ < R) (hex : ∃ t, R ≤ ‖x t‖) :
    ∃ T : HorizonTime H, 0 < (T : ℝ) ∧ ‖x T‖ = R ∧ ∀ t, t ≤ T → ‖x t‖ ≤ R := by
  let g := fun t : ℝ ↦ ‖x.IccExtend hH t‖
  have hg : Continuous g := by dsimp [g]; fun_prop
  have he (t : HorizonTime H) : g t = ‖x t‖ := by
    dsimp [g]
    rw [Set.IccExtend_val hH x t]
  have hg0 : g 0 < R := by simpa only [he ⟨0, le_rfl, hH⟩] using hx0
  have hit (t : HorizonTime H) (ht : R ≤ ‖x t‖) :
      ∃ s : HorizonTime H, s ≤ t ∧ ‖x s‖ = R := by
    obtain ⟨s,hs,hgs⟩ := intermediate_value_Icc t.property.1 hg.continuousOn
      (show R ∈ Icc (g 0) (g t) from ⟨hg0.le, by rw [he]; exact ht⟩)
    let s' : HorizonTime H := ⟨s,hs.1,hs.2.trans t.property.2⟩
    exact ⟨s',hs.2,(he s').symm.trans hgs⟩
  have hn : ({t : HorizonTime H | ‖x t‖ = R} : Set (HorizonTime H)).Nonempty := by
    obtain ⟨t,ht⟩ := hex
    obtain ⟨s,_,hs⟩ := hit t ht
    exact ⟨s,hs⟩
  have hc : IsCompact {t : HorizonTime H | ‖x t‖ = R} :=
    (isClosed_eq x.continuous.norm continuous_const).isCompact
  obtain ⟨T,hT,hmin⟩ := hc.exists_isMinOn hn continuous_subtype_val.continuousOn
  have hpos : 0 < (T : ℝ) := by
    by_contra hh
    have hT0 : T = ⟨0, le_rfl, hH⟩ := Subtype.ext (le_antisymm (le_of_not_gt hh) T.property.1)
    rw [hT0] at hT
    change ‖x ⟨0, le_rfl, hH⟩‖ = R at hT
    linarith
  refine ⟨T,hpos,hT,fun t ht ↦ ?_⟩
  by_contra hnR
  have hRt : R < ‖x t‖ := lt_of_not_ge hnR
  obtain ⟨s,hst,hs⟩ := hit t hRt.le
  have hTs : (T : ℝ) ≤ s := hmin hs
  have hst' : s < t := lt_of_le_of_ne hst (by intro heq; rw [heq] at hs; linarith)
  exact (not_lt_of_ge hTs) (hst'.trans_le ht)

end
end MindFormal

import MindFormal.Tools.A695LearningValue.RecallControl
import MindFormal.Tools.A695LearningValue.OULinearOrder

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set Filter Topology
open scoped NNReal

def probeRamp (H : ℝ≥0) (a α : ℝ) : C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ a+(α-a)*((t : ℝ)/(H : ℝ)),by fun_prop⟩

theorem probeRamp_bounds (H : ℝ≥0) (hH : 0 < H) {a α : ℝ}
    (ha : 0 ≤ a) (haα : a ≤ α) (t : HorizonTime (H : ℝ)) :
    0 ≤ probeRamp H a α t ∧ probeRamp H a α t ≤ α := by
  have hd0 : 0 ≤ (t : ℝ)/(H : ℝ) := div_nonneg t.property.1 H.coe_nonneg
  have hd1 : (t : ℝ)/(H : ℝ) ≤ 1 :=
    (div_le_one (show (0 : ℝ) < H from hH)).mpr t.property.2
  change 0 ≤ a+(α-a)*((t : ℝ)/(H : ℝ)) ∧ a+(α-a)*((t : ℝ)/(H : ℝ)) ≤ α
  constructor
  · exact add_nonneg ha (mul_nonneg (sub_nonneg.mpr haα) hd0)
  · nlinarith

theorem probeRamp_maximum (H : ℝ≥0) (hH : 0 < H) {a α : ℝ}
    (ha : 0 ≤ a) (haα : a ≤ α) : pathMaximum (probeRamp H a α)=α := by
  apply le_antisymm
  · obtain ⟨t,ht⟩ := pathMaximum_attained H.coe_nonneg (probeRamp H a α)
    rw [← ht]
    exact (probeRamp_bounds H hH ha haα t).2
  · have he : probeRamp H a α ⟨H,H.coe_nonneg,le_rfl⟩=α := by
      change a+(α-a)*((H : ℝ)/(H : ℝ))=α
      rw [div_self (ne_of_gt (show (0 : ℝ) < H from hH))]
      ring
    calc
      α = probeRamp H a α ⟨H,H.coe_nonneg,le_rfl⟩ := he.symm
      _ ≤ pathMaximum (probeRamp H a α) := le_pathMaximum _ _

/-- For every strictly larger learned coefficient there is one continuous
source path on which only that coefficient crosses the positive gate. -/
theorem recall_separating_control (H : ℝ≥0) (hH : 0 < H) {a γ α K L : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hα : 0 < α) (haα : a < α) (hKL : K < L) :
    ∃ w : C(Icc (0 : ℝ≥0) H, ℝ), w ⟨0,bot_le,bot_le⟩=0 ∧
      pathMaximum (centeredOU H a γ (K • recallForcing (H : ℝ)) w) < α ∧
      α < pathMaximum (centeredOU H a γ (L • recallForcing (H : ℝ)) w) := by
  let x := probeRamp H a α
  let w := recallControl H γ K x
  have hx0 : x ⟨0,le_rfl,H.coe_nonneg⟩=a := by simp [x,probeRamp]
  have hpath : centeredOU H a γ (K • recallForcing (H : ℝ)) w=x := by
    simpa only [hx0] using recallControl_path H (ne_of_gt hγ) K x
      (fun t ↦ (probeRamp_bounds H hH ha haα.le t).1)
  have hmax : pathMaximum (centeredOU H a γ (K • recallForcing (H : ℝ)) w)=α := by
    rw [hpath]
    exact probeRamp_maximum H hH ha haα.le
  have hupper : α < pathMaximum (centeredOU H a γ (L • recallForcing (H : ℝ)) w) := by
    simpa only [zero_add] using ou_maximum_strict_recall H ha hα haα hKL γ 0 rfl w
      (by simpa only [zero_add] using hmax)
  have hcont : Continuous (fun θ : ℝ ↦
      pathMaximum (centeredOU H a γ (L • recallForcing (H : ℝ)) (w+linearPath H θ))) :=
    (pathMaximum_continuous (H : ℝ)).comp ((centeredOU_joint_continuous H γ).comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.add (linearPath_continuous H)))))
  have hz : linearPath H 0=0 := by ext t; simp [linearPath]
  have hnear : ∀ᶠ θ in 𝓝 (0 : ℝ), α < pathMaximum
      (centeredOU H a γ (L • recallForcing (H : ℝ)) (w+linearPath H θ)) :=
    hcont.continuousAt.tendsto.eventually
      (eventually_gt_nhds (by simpa only [hz,add_zero] using hupper))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let θ := -δ/2
  have hθ : θ < 0 := by dsimp only [θ]; linarith
  have hθball : dist θ 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_neg hθ]
    dsimp only [θ]
    linarith
  have hle : pathMaximum (centeredOU H a γ (K • recallForcing (H : ℝ))
      (w+linearPath H θ)) ≤ α := by
    rw [← hmax]
    apply pathMaximum_mono H.coe_nonneg
    intro t
    simpa only [hz,add_zero] using centeredOU_linear_order H a hγ.le hθ.le
      (K • recallForcing (H : ℝ)) w t
  have hne : pathMaximum (centeredOU H a γ (K • recallForcing (H : ℝ))
      (w+linearPath H θ)) ≠ α := by
    intro he
    have hh := ou_maximum_strict_linear H ha hγ hα haα
      (K • recallForcing (H : ℝ)) (by simp [recallForcing_zero]) w hθ he
    rw [hz,add_zero,hmax] at hh
    exact (lt_irrefl α) hh
  refine ⟨w+linearPath H θ,?_,lt_of_le_of_ne hle hne,hball hθball⟩
  change recallControl H γ K x ⟨0,bot_le,bot_le⟩+θ*(0 : ℝ)=0
  rw [recallControl_zero]
  ring

end
end MindFormal.A695LearningValue

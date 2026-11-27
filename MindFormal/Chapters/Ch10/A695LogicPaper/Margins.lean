import MindFormal.Chapters.Ch10.L82.FiniteBattery
import MindFormal.Run.A695LogicPaper.WeightedTail
import MindFormal.Run.A641Awareness.Activity
import MindFormal.Tools.ScalarRestart

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows A630NativeMargins Logic Logic.L82 ReflectedOU
open scoped NNReal ENNReal BigOperators Topology

theorem weighted_lift {Ω : Type*} {H : ℝ≥0} (ν : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (w : C(HorizonTime H, ℝ))
    (hw : ∀ t, w t = X ⟨t, t.property.1⟩ ω) (t : HorizonTime H) :
    lift H.coe_nonneg ν w t = Real.exp (ν*H) *
      discountedPrimitive ν H X ⟨t, t.property.1⟩ ω := by
  have hexp (s : ℝ) : Real.exp (ν*H) * expWeight ν H s = Real.exp (ν*s) := by
    rw [expWeight, ← Real.exp_add]
    congr 1
    ring
  have hi : Real.exp (ν*H) * (ν * ∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp (-ν*((H : ℝ)-s))*X s.toNNReal ω) =
      ∫ s in (0 : ℝ)..(t : ℝ), ν*Real.exp (ν*s)*w.IccExtend H.coe_nonneg s := by
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le t.property.1] at hs
    let r : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
    rw [show w.IccExtend H.coe_nonneg s = w r from Set.IccExtend_val _ w r, hw r]
    have ht : (⟨(r : ℝ), r.property.1⟩ : ℝ≥0) = s.toNNReal := by
      ext
      exact (Real.coe_toNNReal _ hs.1).symm
    rw [ht]
    change Real.exp (ν*H)*ν*(expWeight ν H s*X s.toNNReal ω) = _
    rw [show Real.exp (ν*H)*ν*(expWeight ν H s*X s.toNNReal ω) =
      ν*(Real.exp (ν*H)*expWeight ν H s)*X s.toNNReal ω by ring, hexp]
  change Real.exp (ν*t)*w t - _ = _
  unfold discountedPrimitive
  rw [mul_sub, ← hi]
  apply congrArg₂ (· - ·)
  · calc
      _ = (Real.exp (ν*H) * expWeight ν H (t : ℝ)) *
          X ⟨t, t.property.1⟩ ω := by rw [hexp, hw t]
      _ = _ := mul_assoc _ _ _
  · rfl

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def completeTarget (a : A) (i : Fin (N a)) (ω : Ω) (s : ℝ) : ℝ :=
  GivenCompleteHistory.target E.observed a s.toNNReal ω i

omit [Fintype J] in
/-- The complete native scalar equation, with its target integrability
derived from the local native equation and continuous activity. -/
theorem complete_activity (a : A) (H : ℝ≥0) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∃ (x w : C(HorizonTime H, ℝ)),
      (∀ t, x t = mindActivity (E.observed.path a ⟨t, t.property.1⟩ ω) i) ∧
      (∀ t, w t = CompleteProjection.coordinateInnovation E a
        (.inr (.inl i)) ⟨t, t.property.1⟩ ω) ∧
      IntervalIntegrable (completeTarget E a i ω) volume 0 H ∧
      ScalarDynamics H.coe_nonneg x w (fun s ↦
        (E.observed.member a).activity.ν*(completeTarget E a i ω s-x.IccExtend H.coe_nonneg s)) ∧
      w ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
  filter_upwards [A641Awareness.native_activity E a H i hlo hup] with ω hω
  obtain ⟨x, w, f, hx, hw, hf, hd, hz⟩ := hω
  have hd' := hd.congr_forcing (g := fun s ↦
    (E.observed.member a).activity.ν*(completeTarget E a i ω s-x.IccExtend H.coe_nonneg s)) (by
      intro s hs
      dsimp only
      let t : HorizonTime H := ⟨s, hs.1.le, hs.2.le⟩
      rw [show x.IccExtend H.coe_nonneg s = x t from Set.IccExtend_val _ x t]
      have he : s.toNNReal = (⟨t, t.property.1⟩ : ℝ≥0) := by
        ext
        exact Real.coe_toNNReal _ hs.1.le
      simpa only [completeTarget, he] using hf t)
  have ht : IntervalIntegrable (completeTarget E a i ω) volume 0 H := by
    have hi := (hd'.integrable.div_const (E.observed.member a).activity.ν).add
      ((x.IccExtend H.coe_nonneg).continuous.intervalIntegrable (μ := volume) 0 H)
    convert hi using 1
    ext s
    field_simp [(E.observed.member a).activity.ν_pos.ne']
    ring
  exact ⟨x, w, hx, hw, ht, hd', hz⟩

end
end MindFormal.A695LogicPaper

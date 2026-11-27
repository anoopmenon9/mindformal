import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.Ground
set_option linter.style.header false

/-! A bounded measurable physical rule is read on the actual strict-past
record. There is no successful-record or supplied response-law field. -/
namespace MindFormal.ChanceControls
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}

def boundedHistoryWorld (I : EquationInstance N n T Λ J) (G : EquationGround Ω J)
    (sensed : I.sensed = Finset.univ)
    (f : ℝ × FiniteActionHistory (Fin N) → Fin N → ℝ) (hf : Measurable f)
    {cap : ℝ} (hcap : 0 ≤ cap) (hb : ∀ p i, 0 ≤ f p i ∧ f p i ≤ cap) :
    ConstructedWorld I G where
  world := fun t h _ ↦ f (t,h)
  causal := {
    joint := (hf.comp (measurable_fst.prodMk actionPast_measurable)).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (hf.comp
      (measurable_fst.prodMk actionPast_measurable)).comp
        ((measurable_coe_nnreal_real.comp
          (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨cap, hcap, fun t _ ↦ (pi_norm_le_iff_of_nonneg hcap).mpr fun i ↦ by
        change ‖f (t,actionPast t h) i‖ ≤ cap
        rw [Real.norm_eq_abs, abs_of_nonneg (hb (t,actionPast t h) i).1]
        exact (hb (t,actionPast t h) i).2⟩ }
  nonnegative := fun _ h _ t _ i ↦ (hb (t,actionPast t h) i).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (sensed.symm ▸ Finset.mem_univ i))

end
end MindFormal.ChanceControls

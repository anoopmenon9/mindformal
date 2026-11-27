import MindFormal.Example.PageRun
import MindFormal.Run.RestartedExcursion
import MindFormal.Tools.BrownianTubeSupport
set_option linter.style.header false

/-! Joint continuous controls on the page family's own positive innovations. -/
namespace MindFormal.PageReductions
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Every finite collection of activity controls has positive probability
on the original, admitted, fully coupled page experiment. No state trajectory,
winning act, controlled law, or continuity of the hybrid solver is supplied. -/
theorem page_activity_tube (P : PageFamily.Parameters N)
    (G : EquationGround Ω (PageFamily.Coord N)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld (PageFamily.mind P) G)
    (y : Fin N → ℝ≥0 → ℝ) (hy : ∀ i, Continuous (y i)) (hy0 : ∀ i, y i 0 = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    0 < G.μ {ω | ∀ i t, t ≤ H →
      |((PageFamily.experimentWorld P G hG H W).supportHistory ω).driver t
        (.inr (.inl i)) - y i t| < δ} := by
  let E := PageFamily.experimentWorld P G hG H W
  let f : PageFamily.Coord N → ℝ≥0 → ℝ := fun c t ↦ match c with
    | .inr (.inl i) => y i t / P.s
    | _ => 0
  have hf (c) : Continuous (f c) := by
    rcases c with c | (i | (c | c))
    · exact continuous_const
    · exact (hy i).div_const _
    · exact continuous_const
    · exact continuous_const
  have hf0 (c) : f c 0 = 0 := by
    rcases c with c | (i | (c | c)) <;> simp [f, hy0]
  have hp := BrownianTube.joint_brownian_translatedTube G.isBrownian G.joint_independent f hf hf0 H
    (fun _ ↦ δ / P.s) (fun _ ↦ div_pos hδ P.s_pos)
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [E.ownPath_constant (PageFamily.constantNoise P),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω he hg hω i t ht
  have h := hω (.inr (.inl i)) t ht
  rw [E.own_driver_eq hg, he t ht]
  change |loadedSum (PageFamily.matrix P.s (.inr (.inl i))) G.brownian t ω - y i t| < δ
  have hsum : loadedSum (PageFamily.matrix P.s (.inr (.inl i))) G.brownian t ω =
      P.s * G.brownian (.inr (.inl i)) t ω := by
    simp [loadedSum, PageFamily.matrix]
  rw [hsum]
  have hh := mul_lt_mul_of_pos_left h P.s_pos
  change P.s * |G.brownian (.inr (.inl i)) t ω - y i t / P.s| < P.s * (δ / P.s) at hh
  have heq : P.s * (G.brownian (.inr (.inl i)) t ω - y i t / P.s) =
      P.s * G.brownian (.inr (.inl i)) t ω - y i t := by field_simp [P.s_pos.ne']
  calc
    _ = |P.s * (G.brownian (.inr (.inl i)) t ω - y i t / P.s)| := congrArg abs heq.symm
    _ = P.s * |G.brownian (.inr (.inl i)) t ω - y i t / P.s| := by
      rw [abs_mul, abs_of_pos P.s_pos]
    _ < P.s * (δ / P.s) := hh
    _ = δ := by field_simp [P.s_pos.ne']

end
end MindFormal.PageReductions

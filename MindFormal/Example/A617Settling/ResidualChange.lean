import MindFormal.Example.A617Settling.ResidualDriftBounds
import MindFormal.Tools.A617Settling.ProgressiveChange
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Local removal of the complete native physical drift, using the
original Brownian sources and original event information. The D4 row is
left unchanged. The analytic bounds exhaust every finite path segment. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype A] [Nonempty A] in
theorem groundBrownian (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    BrownianFiltration G.μ G.filtration G.brownian :=
  ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩

def noiseDrift (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (t : ℝ≥0) (ω : Ω)
    (j : A × UnconfinedLearning.Coord) : ℝ :=
  if j.2 = .inr (.inr (.inr (0,()))) then 0
    else -nativeDrift ε hε G complete s j.1 t ω j.2 / ε

theorem noiseDrift_progressive (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    Progressive G.filtration (noiseDrift ε hε G complete s) := by
  let X := noiseDrift ε hε G complete s
  have hm (j : A × UnconfinedLearning.Coord) (H : ℝ≥0) :
      StronglyMeasurable[(inferInstance : MeasurableSpace (Iic H)).prod (G.filtration H)]
        (fun p : Iic H × Ω ↦ X p.1 p.2 j) := by
    by_cases hj : j.2 = .inr (.inr (.inr (0,())))
    · simpa only [X, noiseDrift, ite_eq_left hj] using
        (stronglyMeasurable_const (b := (0 : ℝ)) :
          StronglyMeasurable[(inferInstance : MeasurableSpace (Iic H)).prod (G.filtration H)]
            (fun _ : Iic H × Ω ↦ (0 : ℝ)))
    · have hd :
          StronglyMeasurable[(inferInstance : MeasurableSpace (Iic H)).prod (G.filtration H)]
            (fun p : Iic H × Ω ↦ nativeDrift ε hε G complete s j.1 p.1 p.2 j.2) :=
        (continuous_apply j.2).comp_stronglyMeasurable
          (nativeDrift_progressive ε hε G complete s j.1 H)
      convert hd.neg.mul_const ε⁻¹ using 1
      funext p
      simp only [X, noiseDrift, ite_eq_right hj, div_eq_mul_inv]
      rfl
  intro H
  change StronglyMeasurable[(inferInstance : MeasurableSpace (Iic H)).prod (G.filtration H)]
    (fun p : Iic H × Ω ↦ X p.1 p.2)
  let : MeasurableSpace Ω := G.filtration H
  exact (Measurable.of_eval fun j ↦ (hm j H).measurable).stronglyMeasurable

theorem noiseDrift_locally_bounded (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (ω : Ω) (H : ℝ≥0) :
    ∃ n : ℕ, ∀ t ≤ H, ‖noiseDrift ε hε G complete s t ω‖ ≤ n := by
  choose K hK hb using fun a ↦ nativeDrift_locally_bounded ε hε G complete s a ω H
  obtain ⟨n, hn⟩ := exists_nat_ge ((∑ a, K a) / ε)
  refine ⟨n, fun t ht ↦ ?_⟩
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr
  intro j
  unfold noiseDrift
  split_ifs
  · simpa only [norm_zero] using Nat.cast_nonneg (α := ℝ) n
  · rw [norm_div, norm_neg, Real.norm_of_nonneg hε.le]
    calc
      _ ≤ K j.1 / ε := div_le_div_of_nonneg_right
        ((norm_le_pi_norm (nativeDrift ε hε G complete s j.1 t ω) j.2).trans
          (hb j.1 t ht)) hε.le
      _ ≤ (∑ a, K a) / ε := div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun a _ ↦ hK a) (Finset.mem_univ j.1)) hε.le
      _ ≤ n := hn

theorem native_local_change (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) (n : ℕ) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ G.μ ∧ G.μ ≪ Q) ∧
      ∃ W : Ω → (A × UnconfinedLearning.Coord) → C(Icc (0 : ℝ≥0) H, ℝ),
        IdentDistrib W (sourcePaths (groundBrownian G) H) Q G.μ ∧
        ∀ᵐ ω ∂G.μ, ∀ j t, W ω j t = G.brownian j t ω -
          ∫ r in Ioc 0 (t : ℝ≥0),
            clampBox (n : ℝ≥0) (noiseDrift ε hε G complete s r ω) j ∂timeMeasure := by
  let : IsProbabilityMeasure G.μ := G.probability
  exact progressive_change_paths (groundBrownian G)
    (progressive_clampBox (noiseDrift_progressive ε hε G complete s) n) n
    (fun _ _ ↦ mem_closedBall_zero_iff.mp (clampBox_mem _ _)) H

end
end MindFormal.A617Settling.Residual

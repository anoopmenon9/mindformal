import MindFormal.Equations.AssembledDrift
import MindFormal.Tools.LocalizedReflectedODE
set_option linter.style.header false

/-!
02.12: primitive regularity for the I--III/D4 fixed-mode coefficient map.
The conditions are on chosen functions, not on a solution or assembled growth.
Functions are represented on real coordinate spaces; an application whose
primitive domain is only the physical orthant uses the verified retractions
and binary-mode extension in PhysicalCoefficientRegularity. Only constant
additive noise is covered by the application.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

/-- 02.12, constant-amplitude coefficient algebra. For a metric argument
space and a finite coordinate family in a normed additive group, coordinatewise local Lipschitz
regularity implies local Lipschitz regularity of the complete vector map.
The finite neighborhood intersection retains every coordinate. -/
theorem localLipschitz_pi {E J F : Type*} [PseudoMetricSpace E] [Fintype J]
    [NormedAddCommGroup F] {f : E → J → F} (hf : ∀ j, LocallyLipschitz (fun z ↦ f z j)) :
    LocallyLipschitz f := by
  classical
  intro x
  choose K U hU hL using fun j ↦ hf j x
  refine ⟨∑ j, K j, ⋂ j, U j, Filter.iInter_mem.mpr hU, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have h := (hL j).dist_le_mul a (mem_iInter.mp ha j) b (mem_iInter.mp hb j)
  have hk : K j ≤ ∑ i, K i := Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  simpa only [dist_eq_norm, Pi.sub_apply] using
    h.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hk) dist_nonneg)

/-- 02.12, constant-amplitude coefficient algebra. The product of two
locally Lipschitz real functions on any metric argument space is locally
Lipschitz. This is local multiplication, not a false global product bound. -/
theorem localLipschitz_real_mul {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun z ↦ f z * g z) := by
  exact (show ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1 * z.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

/-- 02.12, constant-amplitude coefficient algebra. A locally Lipschitz
real function on a metric space that is nonzero at every argument has a
locally Lipschitz reciprocal. Nonvanishing is needed only locally; the
assembled pool supplies it through its strictly positive floor. -/
theorem localLipschitz_real_inv {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} (hf : LocallyLipschitz f) (hn : ∀ z, f z ≠ 0) :
    LocallyLipschitz (fun z ↦ (f z)⁻¹) := by
  intro x
  obtain ⟨K, U, hU, hK⟩ := (hasStrictDerivAt_inv (hn x)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨L, V, hV, hL⟩ := hf x
  refine ⟨K * L, V ∩ f ⁻¹' U, inter_mem hV (hf.continuous.continuousAt hU), ?_⟩
  exact hK.comp (hL.mono inter_subset_left) (fun _ h ↦ h.2)

/-- 02.12, constant-amplitude coefficient algebra. A finite sum of locally
Lipschitz real functions on a metric space is locally Lipschitz, including
an empty sum. Every pool, row and residual contributor can therefore remain. -/
theorem localLipschitz_sum {E J : Type*} [PseudoMetricSpace E] [Fintype J]
    {f : J → E → ℝ} (hf : ∀ j, LocallyLipschitz (f j)) :
    LocallyLipschitz (fun z ↦ ∑ j, f j z) := by
  classical
  have h (s : Finset J) : LocallyLipschitz (fun z ↦ ∑ j ∈ s, f j z) := by
    induction s using Finset.induction_on with
    | empty => simpa using (LocallyLipschitz.const (0 : ℝ) : LocallyLipschitz (fun _ : E ↦ (0 : ℝ)))
    | @insert j s hj ih => simpa [Finset.sum_insert hj] using (hf j).add ih
  exact h Finset.univ

/-- 02.12: primitive C1 regularity needed for the ordinary-floor,
constant-amplitude fixed-mode drift. Local Lipschitz conditions are imposed on
chosen functions; linear growth is imposed only on drive, delivery and response,
and the write gain is globally bounded as declared in II. Presence and its
specified derivative need only be locally Lipschitz. The derivative's actual
identity along D4 is a separate equation-identification obligation. -/
structure MindCoefficientRegularity {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] (d : MindDriftData C n T Λ) : Prop where
  transform : LocallyLipschitz d.transform.ψ
  drive : LocallyLipschitz (fun z : ℝ × ℝ × (Fin n → T → ℝ) ↦ d.drive z.1 z.2.1 z.2.2)
  residue : LocallyLipschitz d.residue
  presence : LocallyLipschitz d.presence
  derivative : LocallyLipschitz d.presenceDerivative
  reward : LocallyLipschitz d.reward
  response : LocallyLipschitz d.response
  gain : LocallyLipschitz d.gain
  beta_nonnegative : 0 ≤ d.β
  beta_le_one : d.β ≤ 1
  drive_growth : ∃ D : ℝ, 0 ≤ D ∧ ∀ u q v,
    |d.drive u q v| ≤ D * (1 + |u| + |q| + ‖v‖)
  reward_growth : ∃ A : ℝ, 0 ≤ A ∧ ∀ u, ‖d.reward u‖ ≤ A * (1 + ‖u‖)
  response_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖d.response z‖ ≤ K * (1 + ‖z‖)
  gain_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |d.gain z| ≤ M

end
end MindFormal

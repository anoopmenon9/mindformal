import MindFormal.Equations.AssembledDrift
set_option linter.style.header false

/-!
02.12, constant additive amplitudes: an obstruction to the *unlocalized*
global-linear-growth step requested in ORDER 1874. It is not an obstruction
to the paper's staged nonexplosion argument. The example retains both II
writers, III, D4 and the complete pool. All primitive functions are globally
Lipschitz, the gain is bounded and positive, and c has constant derivative.
Noise may have constant unit loading in every required coordinate; its value
does not enter the drift calculation. No Brownian existence axiom is added.
-/

namespace MindFormal
noncomputable section
open scoped NNReal

/-- 02.12: one content, one value element/horizon/trace; all positive rates
and the pool floor are one, g=1/4, beta=1/2, psi is the positive part,
D=u+q, c(r)=R(r)=r, M=1, k and delivery are identity. Input and attention
have their physical domains u>=0 and q in {0,1}. Inactive constant readouts
with thresholds one admit an interval with no native events or focus. -/
def oneContentDriftData : MindDriftData Unit 1 Unit Unit where
  activity := ⟨1, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  transform := {
    ψ := fun z ↦ max z 0
    nonneg := fun _ ↦ le_max_right _ _
    zero_of_nonpos := fun _ h ↦ max_eq_right h
    increasing := by
      intro a ha b hb hab
      change 0 < a at ha
      change 0 < b at hb
      simpa only [max_eq_left (le_of_lt ha), max_eq_left (le_of_lt hb)] using hab }
  β := 1 / 2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  drive := fun u q _ ↦ u + q
  residue := fun r ↦ r ()
  presence := fun r ↦ r ()
  presenceDerivative := fun _ _ ↦ 1
  reward := fun u _ ↦ u ()
  response := id
  gain := fun _ ↦ 1

/-- 02.12, constant-amplitude coefficient check. Every primitive of the
specified one-content coefficients is globally Lipschitz: transform, presence,
residue, delivery and response have constant one, presence derivative and gain
constant zero, and the joint input/attention/value drive constant two. These
are regularity proofs of the functions, not assumptions on the assembled drift. -/
theorem oneContent_primitives_lipschitz :
    LipschitzWith 1 oneContentDriftData.transform.ψ ∧
    LipschitzWith 1 oneContentDriftData.presence ∧
    LipschitzWith 1 oneContentDriftData.residue ∧
    LipschitzWith 0 oneContentDriftData.presenceDerivative ∧
    LipschitzWith 1 oneContentDriftData.reward ∧
    LipschitzWith 1 oneContentDriftData.response ∧
    LipschitzWith 0 oneContentDriftData.gain ∧
    LipschitzWith 2 (fun z : ℝ × ℝ × (Fin 1 → Unit → ℝ) ↦
      oneContentDriftData.drive z.1 z.2.1 z.2.2) := by
  refine ⟨LipschitzWith.id.max_const 0, LipschitzWith.eval (),
    LipschitzWith.eval (), LipschitzWith.const _, ?_, LipschitzWith.id,
    LipschitzWith.const _, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))).mpr
    intro b
    exact norm_le_pi_norm (u - v) ()
  · convert (LipschitzWith.prod_fst.add
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd) :
      LipschitzWith (1 + 1 * 1) (fun z : ℝ × ℝ × (Fin 1 → Unit → ℝ) ↦
        z.1 + z.2.1)) using 1 <;> norm_num [oneContentDriftData]

/-- 02.12, constant-amplitude C1 verification. For any two normed additive
commutative groups and a globally K-Lipschitz primitive f, its norm is at most
(norm(f(0))+K)*(1+norm(z)). This derives linear growth for every primitive in
oneContent_primitives_lipschitz; it makes no assertion about their assembled
products, which the obstruction theorem treats separately. -/
theorem primitive_linear_growth {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) (z : E) :
    ‖f z‖ ≤ (‖f 0‖ + K) * (1 + ‖z‖) := by
  have h := hf.dist_le_mul z 0
  rw [dist_eq_norm, dist_zero_right] at h
  calc
    _ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (K : ℝ) * ‖z‖ + ‖f 0‖ := add_le_add h le_rfl
    _ ≤ _ := by nlinarith [norm_nonneg (f 0), norm_nonneg z, K.coe_nonneg]

end
end MindFormal

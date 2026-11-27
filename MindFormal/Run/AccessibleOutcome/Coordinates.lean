import MindFormal.Run.AccessibleOutcome.Reference
import MindFormal.Tools.DeterministicBrownianShift.FiniteEnergyControl
set_option linter.style.header false

namespace MindFormal.AccessibleOutcome
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 02.20 RP17: all scalar coordinates with innovations in I--III.
The deterministic D4 coordinates are retained in the full state separately. -/
abbrev Noisy (N n : ℕ) (T : Type*) :=
  (Fin N × Fin N) ⊕ (Fin N ⊕ (Fin N × Fin n × T))

/-- 02.20 RP17: embed every noisy scalar coordinate in the complete state. -/
def noisyIndex {N n : ℕ} {T Λ : Type*} : Noisy N n T → CoordinateIndex (Fin N) n T Λ
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr iba) => .inr (.inr (.inl iba))

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 RP17: the continuous linear projection of the full state onto
all noisy coordinates, without selecting only the desired activity. -/
def noisyProjection : MindState (Fin N) n T Λ →L[ℝ] (Noisy N n T → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (noisyIndex j)

/-- 02.20 RP17: include a noisy vector in the full state with zero trace
innovations. This does not remove D4 from the full drift. -/
def noisyInclusion : (Noisy N n T → ℝ) →L[ℝ] MindState (Fin N) n T Λ :=
  ContinuousLinearMap.pi fun c ↦ match c with
    | .inl ij => ContinuousLinearMap.proj (.inl ij)
    | .inr (.inl i) => ContinuousLinearMap.proj (.inr (.inl i))
    | .inr (.inr (.inl iba)) => ContinuousLinearMap.proj (.inr (.inr iba))
    | .inr (.inr (.inr _)) => 0

omit [Fintype T] [Fintype Λ] in
/-- 02.20 RP17: projecting the included vector preserves every noisy
coordinate exactly. -/
theorem projection_inclusion (v : Noisy N n T → ℝ) :
    (noisyProjection (Λ := Λ)) (noisyInclusion v) = v := by
  ext j
  rcases j with ij | (i | iba) <;> rfl

/-- 02.20 RP18: adding zero trace coordinates cannot enlarge the maximum
norm of an innovation vector. -/
theorem inclusion_norm_le (v : Noisy N n T → ℝ) :
    ‖(noisyInclusion (Λ := Λ)) v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro c
  rcases c with ij | (i | (iba | il))
  · exact norm_le_pi_norm v (.inl ij)
  · exact norm_le_pi_norm v (.inr (.inl i))
  · exact norm_le_pi_norm v (.inr (.inr iba))
  · simpa only [noisyInclusion, ContinuousLinearMap.pi_apply,
      zero_apply, norm_zero] using norm_nonneg v

/-- 02.20 RP18: the constant loading on all noisy scalar coordinates,
extended by zero trace rows on the complete state. -/
def fullLoading (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) :
    (Noisy N n T → ℝ) →L[ℝ] MindState (Fin N) n T Λ :=
  noisyInclusion.comp S.toContinuousLinearMap

/-- 02.20 RP18: the full-state loading error is bounded by the induced
maximum-norm matrix constant used in the source's reflected estimate. -/
theorem loading_norm_le (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (v : Noisy N n T → ℝ) :
    ‖(fullLoading (Λ := Λ) S) v‖ ≤ ‖S.toContinuousLinearMap‖ * ‖v‖ :=
  (inclusion_norm_le (S v)).trans (S.toContinuousLinearMap.le_opNorm v)

/-- 02.20 RP17: the exact inverse-loading deterministic derivative. Its
full drift includes every relation writer, value residual and pool term. -/
def controlDerivative (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (R : ℝ → MindState (Fin N) n T Λ) (g : ℝ → MindState (Fin N) n T Λ)
    (t : ℝ) : Noisy N n T → ℝ :=
  S.symm (noisyProjection (fun c ↦ deriv (fun s ↦ R s c) t - g t c))

omit [Fintype T] [Fintype Λ] in
/-- 02.20 RP17: applying the invertible loading recovers every noisy
component of proposed derivative minus complete drift. -/
theorem loading_controlDerivative
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (R : ℝ → MindState (Fin N) n T Λ) (g : ℝ → MindState (Fin N) n T Λ)
    (t : ℝ) (j : Noisy N n T) :
    fullLoading (Λ := Λ) S (controlDerivative S R g t) (noisyIndex j) =
      deriv (fun s ↦ R s (noisyIndex j)) t - g t (noisyIndex j) := by
  change noisyInclusion
    (S (S.symm (noisyProjection (fun c ↦ deriv (fun s ↦ R s c) t - g t c))))
      (noisyIndex j) = _
  rw [S.apply_symm_apply]
  rcases j with ij | (i | iba) <;> rfl

end
end MindFormal.AccessibleOutcome

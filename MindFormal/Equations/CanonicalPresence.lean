import MindFormal.Equations.AssembledDrift
import MindFormal.Equations.PhysicalCoefficientRegularity
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- 02.12: the specified presence gradient as a continuous linear map. -/
def presenceDifferential {C T Λ : Type*} {n : ℕ} [Fintype Λ]
    (d : MindDriftData C n T Λ) (r : Λ → ℝ) : (Λ → ℝ) →L[ℝ] ℝ :=
  ∑ l, d.presenceDerivative r l • ContinuousLinearMap.proj l

end
end MindFormal

namespace MindFormal
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq

/-- 02.12, EQUATIONS §2: physical C1 conditions for all coefficient
reads EXCEPT the auxiliary gradient slot. That slot is discarded; the actual
presence derivative is used below. No gradient-identity premise is present. -/
structure PresenceIndependentRegularity {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] (d : MindDriftData C n T Λ) : Prop where
  transform : LocallyLipschitz d.transform.ψ
  drive : ∀ q ∈ ({0,1} : Set ℝ),
    LipschitzOnBalls (fun z : ℝ × (Fin n → T → ℝ) ↦ d.drive z.1 q z.2) {z | 0 ≤ z.1}
  residue : LipschitzOnBalls d.residue {z | 0 ≤ z}
  presence : LipschitzOnBalls d.presence {z | 0 ≤ z}
  reward : LipschitzOnBalls d.reward {z | 0 ≤ z}
  response : LocallyLipschitz d.response
  gain : LipschitzOnBalls d.gain {z | 0 ≤ z}
  beta_nonnegative : 0 ≤ d.β
  beta_le_one : d.β ≤ 1
  drive_growth : ∃ G : ℝ, 0 ≤ G ∧ ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v,
    |d.drive u q v| ≤ G*(1+u+‖v‖)
  reward_growth : ∃ A : ℝ, 0 ≤ A ∧ ∀ u, 0 ≤ u → ‖d.reward u‖ ≤ A*(1+‖u‖)
  response_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖d.response z‖ ≤ K*(1+‖z‖)
  gain_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, 0 ≤ z → |d.gain z| ≤ M


/-- EQUATIONS §2: the gradient is defined by the actual derivative within
its nonnegative trace domain, evaluated on the coordinate vectors. -/
def canonicalPresenceGradient {Λ : Type*} [Fintype Λ]
    (c : (Λ → ℝ) → ℝ) (r : Λ → ℝ) (l : Λ) : ℝ :=
  (fderivWithin ℝ c {r | 0 ≤ r} r) (Pi.single l 1)

/-- EQUATIONS §2: replace the auxiliary gradient slot by c's derivative.
All other coefficients, both writers and every coordinate are preserved. -/
def canonicalPresenceData {C T Λ : Type*} {n : ℕ} [Fintype Λ]
    (d : MindDriftData C n T Λ) : MindDriftData C n T Λ :=
  {d with presenceDerivative := canonicalPresenceGradient d.presence}

/-- EQUATIONS §2, 02.12: the coordinate gradient reconstructs the full
continuous linear derivative, including an empty trace band. Finite indices
and an arbitrary c suffice for this algebraic identity; no derivative identity
is an assumption. The stochastic use is constant additive amplitudes. -/
theorem canonicalPresence_differential {C T Λ : Type*} {n : ℕ} [Fintype Λ]
    (d : MindDriftData C n T Λ) (r : Λ → ℝ) :
    presenceDifferential (canonicalPresenceData d) r =
      fderivWithin ℝ d.presence {r | 0 ≤ r} r := by
  classical
  ext v
  simp only [presenceDifferential, canonicalPresenceData, canonicalPresenceGradient,
    sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hv : v = ∑ l, v l • Pi.single l (1 : ℝ) := by
    ext l
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- EQUATIONS §2, 02.12: differentiability on the nonnegative orthant
implies the exact derivative identity required by the presence chain rule
for canonicalPresenceData. Lipschitz continuity of the derivative is used
separately for coefficient regularity, not assumed as this conclusion.
This supplies the identity for constant-additive physical solutions. -/
theorem canonicalPresence_hasFDeriv {C T Λ : Type*} {n : ℕ} [Fintype Λ]
    (d : MindDriftData C n T Λ)
    (hc : DifferentiableOn ℝ d.presence {r | 0 ≤ r}) (r : Λ → ℝ) (hr : 0 ≤ r) :
    HasFDerivWithinAt (canonicalPresenceData d).presence
      (presenceDifferential (canonicalPresenceData d) r) {r | 0 ≤ r} r := by
  rw [canonicalPresence_differential]
  exact (hc r hr).hasFDerivWithinAt

/-- EQUATIONS §2, 02.12: a derivative Lipschitz on bounded parts of the
nonnegative orthant has a coordinate gradient with the same bounded-set
Lipschitz constants. The maximum norm and norm-one coordinate vectors prove
this; finite trace indices and the stated actual derivative regularity suffice. -/
theorem canonicalPresence_lipschitz {Λ : Type*} [Fintype Λ]
    (c : (Λ → ℝ) → ℝ)
    (hc : LipschitzOnBalls (fderivWithin ℝ c {r | 0 ≤ r}) {r | 0 ≤ r}) :
    LipschitzOnBalls (canonicalPresenceGradient c) {r | 0 ≤ r} := by
  classical
  intro R hR
  obtain ⟨K, hK⟩ := hc R hR
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro l
  calc
    dist (canonicalPresenceGradient c r l) (canonicalPresenceGradient c s l) ≤
        dist (fderivWithin ℝ c {r | 0 ≤ r} r)
          (fderivWithin ℝ c {r | 0 ≤ r} s) := by
      simp only [canonicalPresenceGradient, dist_eq_norm]
      have hn := (fderivWithin ℝ c {r | 0 ≤ r} r -
        fderivWithin ℝ c {r | 0 ≤ r} s).le_opNorm (Pi.single l 1)
      simpa only [sub_apply, Pi.norm_single, norm_one, mul_one] using hn
    _ ≤ K * dist r s := hK.dist_le_mul r hr s hs

/-- 02.12, EQUATIONS §2: all physical coefficient regularity is obtained
from the primitive reads and bounded-set Lipschitz continuity of the actual
presence derivative. No regularity or identity for a separately supplied
gradient is required. This is the coefficient constructor used by the final
constant-amplitude theorem; differentiability supplies the chain rule separately. -/
theorem canonicalPresence_regular_of_primitives {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : PresenceIndependentRegularity d)
    (hc : LipschitzOnBalls (fderivWithin ℝ d.presence {r | 0 ≤ r}) {r | 0 ≤ r}) :
    PhysicalCoefficientRegularity (canonicalPresenceData d) := by
  exact ⟨hd.transform, hd.drive, hd.residue, hd.presence,
    canonicalPresence_lipschitz d.presence hc, hd.reward, hd.response, hd.gain,
    hd.beta_nonnegative, hd.beta_le_one, hd.drive_growth, hd.reward_growth,
    hd.response_growth, hd.gain_bound⟩

end
end MindFormal

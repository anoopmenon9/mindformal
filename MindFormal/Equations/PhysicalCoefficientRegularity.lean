import MindFormal.Equations.PhysicalExtensions
import MindFormal.Equations.AssembledRegularity
set_option linter.style.header false

/-!
02.12: primitive regularity on the paper's actual domains, and its verified
extension for the local reflected construction. C1 is not strengthened to
regularity at negative input/trace/gain arguments or nonbinary modes.
Stochastic application is restricted to constant additive amplitudes.
-/

namespace MindFormal
noncomputable section
open Set
open scoped NNReal Topology

/-- 02.12: the primitive part of C1 needed for fixed-mode continuation, on
physical argument domains. The two drive branches have bounded-set Lipschitz
constants and a common linear-growth constant in u and values; finiteness of
the two modes permits common constants. Presence/residue/its specified
derivative, reward and gain are only required on their nonnegative domains.
The identification of the specified derivative with c's derivative is a
separate equation identity, unused by the nonexplosion estimates. -/
structure PhysicalCoefficientRegularity {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] (d : MindDriftData C n T Λ) : Prop where
  transform : LocallyLipschitz d.transform.ψ
  drive : ∀ q ∈ ({0,1} : Set ℝ),
    LipschitzOnBalls (fun z : ℝ × (Fin n → T → ℝ) ↦ d.drive z.1 q z.2) {z | 0 ≤ z.1}
  residue : LipschitzOnBalls d.residue {z | 0 ≤ z}
  presence : LipschitzOnBalls d.presence {z | 0 ≤ z}
  derivative : LipschitzOnBalls d.presenceDerivative {z | 0 ≤ z}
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

/-- 02.12: explicit real-coordinate extension. Positive-part retractions
are used only inside primitive reads; the D4 trace drift itself is unchanged.
The two attention branches are extended by bounded convex interpolation. -/
def extendMindData {C T Λ : Type*} {n : ℕ} (d : MindDriftData C n T Λ) :
    MindDriftData C n T Λ :=
  {d with
    drive := extendedDrive d.drive
    residue := d.residue ∘ positiveVector
    presence := d.presence ∘ positiveVector
    presenceDerivative := d.presenceDerivative ∘ positiveVector
    reward := d.reward ∘ positiveVector
    gain := d.gain ∘ positiveMatrix}

/-- 02.12, constant-amplitude primitive-domain verification. For finite
indices, PhysicalCoefficientRegularity implies that extendMindData satisfies
all the real-coordinate MindCoefficientRegularity hypotheses. Each local
Lipschitz and growth premise used in the assembled continuation is thus
proved from physical-domain primitives; no extension existence or outside-
domain regularity is a hypothesis. Signed values and relations are retained. -/
theorem extendMindData_regular {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d) :
    MindCoefficientRegularity (extendMindData d) := by
  have hr := positiveVector_properties (J := Λ)
  have hu := positiveVector_properties (J := C)
  have hm := positiveMatrix_properties (J := T) (K := Fin n)
  refine ⟨hd.transform,extendedDrive_localLipschitz d.drive hd.drive,
    locallyLipschitz_retract hd.residue hr.1 hr.2.2.1 hr.2.1,
    locallyLipschitz_retract hd.presence hr.1 hr.2.2.1 hr.2.1,
    locallyLipschitz_retract hd.derivative hr.1 hr.2.2.1 hr.2.1,
    locallyLipschitz_retract hd.reward hu.1 hu.2.2.1 hu.2.1,
    hd.response,locallyLipschitz_retract hd.gain hm.1 hm.2.2.1 hm.2.1,
    hd.beta_nonnegative,hd.beta_le_one,?_,?_,hd.response_growth,?_⟩
  · obtain ⟨G,hG,hD⟩ := hd.drive_growth
    exact ⟨G,hG,extendedDrive_growth d.drive hG hD⟩
  · obtain ⟨A,hA,ha⟩ := hd.reward_growth
    refine ⟨A,hA,fun z ↦ ?_⟩
    exact (ha (positiveVector z) (hu.2.2.1 z)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) (hu.2.1 z)) hA)
  · obtain ⟨M,hM,hgain⟩ := hd.gain_bound
    exact ⟨M,hM,fun z ↦ hgain (positiveMatrix z) (hm.2.2.1 z)⟩

/-- Physical inputs and traces make the extended support vector equal to
the original one. This is the support part of `extendMindData_drift_eq`. -/
theorem extendMindData_inputs_eq {C T Λ : Type*} {n : ℕ} [Fintype C]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (hu : 0 ≤ u) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (hr : ∀ i, 0 ≤ mindTrace s i) :
    assembledInputs (extendMindData d) u q s = assembledInputs d u q s := by
  have htr (i : C) : positiveVector (mindTrace s i) = mindTrace s i := by
    funext l
    exact max_eq_left (hr i l)
  have he (i : C) : extendedDrive d.drive (u i) (q i) (mindValue s i) =
      d.drive (u i) (q i) (mindValue s i) := extendedDrive_eq _ (hu i) (hq i) _
  funext i
  simp only [assembledInputs, extendMindData, rawInput, Function.comp_apply, htr, he]

/-- Physical input and traces remove the residual's primitive retractions. -/
theorem extendMindData_residual_eq {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
    (d : MindDriftData C n T Λ) (u : C → ℝ) (s : MindState C n T Λ)
    (hu : 0 ≤ u) (hr : ∀ i, 0 ≤ mindTrace s i) (a : T) :
    assembledResidual (extendMindData d) u s a = assembledResidual d u s a := by
  have htr (i : C) : positiveVector (mindTrace s i) = mindTrace s i :=
    positiveVector_properties.2.2.2 _ (hr i)
  have hu' : positiveVector u = u := positiveVector_properties.2.2.2 _ hu
  funext b
  simp only [assembledResidual, assembledPresenceRate, extendMindData,
    Function.comp_apply, htr, hu']

/-- 02.12, constant-amplitude physical agreement. For finite indices, any
data, nonnegative input array, binary mode array and full state with
nonnegative D4 traces, the extended complete drift equals the original drift.
All pool/residual sums, both II writers, and D4 are retained. No sign is
required for W/v, and extension regularity is not needed for this identity. -/
theorem extendMindData_drift_eq {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Finite T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (hu : 0 ≤ u) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (hr : ∀ i, 0 ≤ mindTrace s i) :
    assembledDrift (extendMindData d) u q s = assembledDrift d u q s := by
  let : Fintype T := Fintype.ofFinite T
  have htr (i : C) : positiveVector (mindTrace s i) = mindTrace s i :=
    positiveVector_properties.2.2.2 _ (hr i)
  have he (i : C) : extendedDrive d.drive (u i) (q i) (mindValue s i) =
      d.drive (u i) (q i) (mindValue s i) := extendedDrive_eq _ (hu i) (hq i) _
  have hp : ∀ z : T → Fin n → ℝ,
      positiveMatrix (fun a b ↦ |z a b|) = (fun a b ↦ |z a b|) :=
    fun z ↦ positiveMatrix_properties.2.2.2 _ (fun a b ↦ abs_nonneg (z a b))
  have hinputs := extendMindData_inputs_eq d u q s hu hq hr
  have hres := extendMindData_residual_eq d u s hu hr
  simp only [assembledDrift,hinputs,hres]
  simp only [extendMindData,Function.comp_apply,htr,he,hp]

end
end MindFormal

import MindFormal.Run.CoholdingCertificate.Native
import MindFormal.Run.AstraCarried.Handoff
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

/-! CT1's deterministic-to-native interface, with a separate preparation
price. The certificate contains only deterministic physical data and
verifiable drift/energy bounds; it contains no acquired stochastic bank,
native event, probability lower bound or successful probe. -/

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory ProbabilityTheory AccessibleOutcome CoholdingCertificate
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0} {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

structure Preparation (C : ConstantSetting H Ω N n T Λ) where
  path : C(HorizonTime H, MindState (Fin N) n T Λ)
  physical : ∀ t, PhysicalMindState (path t)
  initial : path ⟨0, le_rfl, H.coe_nonneg⟩ = C.start.val
  control : Noisy N n T → ℝ → ℝ
  ac : ∀ j, AbsolutelyContinuousOnInterval (control j) 0 (H : ℝ)
  zero : ∀ j, control j 0 = 0
  energy : ∀ j, MemLp (deriv (control j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))
  activities : Finset (Noisy N n T)
  only_activity : ∀ j ∈ activities, ∃ i : Fin N, j = .inr (.inl i)
  unforced : ∀ j, j ∉ activities → control j = fun _ ↦ 0
  innovation : ∀ t : HorizonTime H,
    referenceInnovation C.deterministic path physical t =
      noisyInclusion (fun j ↦ control j t)
  B : ℝ
  B_nonneg : 0 ≤ B
  bounded : ∀ t, ‖path t‖ ≤ B
  clearance : ℝ
  clearance_pos : 0 < clearance
  guards : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
    ‖z.val - path t‖ < clearance → ∀ c j, C.deterministic.guard c z j < 0

def Preparation.price (C : ConstantSetting H Ω N n T Λ) (P : Preparation C)
    (s : Noisy N n T → ℝ) (b : ℝ) : ℝ :=
  (∏ j, BrownianAbsorption.lowerFactor
    (Real.pi ^ 2 * (s j) ^ 2 * (H : ℝ) / (8 * b ^ 2))) ^ 2 *
      Real.exp (-(∑ j ∈ P.activities, ∫ t in Ioc (0 : ℝ) (H : ℝ),
        (deriv (P.control j) t) ^ 2 / (s j) ^ 2))

/-- The price comes from the original finite Brownian family, retaining
every positive II/III loading even though only activity controls are used. -/
theorem Preparation.priced (C : ConstantSetting H Ω N n T Λ) (P : Preparation C)
    (hH : 0 < H) (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hdiag : ∀ v j, C.loading v j = s j * v j) {b : ℝ} (hb : 0 < b)
    (hsmall : 2 * b * Real.exp
      (2 * (fullBoxLipschitz C.deterministic.data C.deterministic.regular
        C.inputBound (P.B + P.clearance) : ℝ) * H) < P.clearance) :
    0 < P.price C s b ∧
      P.price C s b ≤ C.ground.μ.real (nativeCorridor C P.path P.clearance) := by
  exact rawTube_native_price C hH s hs hdiag P.control P.ac P.zero P.energy
    P.activities P.unforced P.path P.physical P.initial P.innovation P.B_nonneg
    P.clearance_pos hb P.bounded hsmall P.guards

/-- Every deterministic certificate admits a strictly positive tube
radius. Its small preparation chance is kept separate from query confidence. -/
theorem Preparation.positive_price (C : ConstantSetting H Ω N n T Λ)
    (P : Preparation C) (hH : 0 < H) (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hdiag : ∀ v j, C.loading v j = s j * v j) :
    ∃ b : ℝ, 0 < b ∧ 0 < P.price C s b ∧
      P.price C s b ≤ C.ground.μ.real (nativeCorridor C P.path P.clearance) := by
  let K := Real.exp
    (2 * (fullBoxLipschitz C.deterministic.data C.deterministic.regular
      C.inputBound (P.B + P.clearance) : ℝ) * H)
  have hK : 0 < K := Real.exp_pos _
  let b := P.clearance / (2 * K + 1)
  have hb : 0 < b := div_pos P.clearance_pos (by positivity)
  refine ⟨b, hb, P.priced C hH s hs hdiag hb ?_⟩
  change 2 * b * K < P.clearance
  have hid : b * (2 * K + 1) = P.clearance :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith

end
end MindFormal.AstraCarried

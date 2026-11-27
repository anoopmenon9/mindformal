import MindTag
import MindFormal.Run.A881MovingReturn.SupportLoss
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory Filter A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped NNReal Topology
variable {N n : ℕ} {T : Type*} [Fintype T]
  {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- 11.8.6, L887. The complete support ratios can reverse the break's
load advantage. A three-port full-I family identifies those ratios,
including self and background. D4 keeps its two-rate/resonant tail.
An explicit zero-bank fading-input comparison loses all useful support,
has limiting input and contraction root zero, and supplies a positive
priced finite no-hit event under the actual live original-noise R5
certificate. No permanent almost-sure exclusion or ordering of distinct
live-learning native trajectories is inferred. -/
@[clause "11.8" 6]
theorem result_11_8_6_L887 (C : ConstantSetting S Ω N n T Unit)
    (F : FormationPlan N n T) (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {εseed pform sx sW α δ D : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hload : ∀ v j, C.loading v j = s j * v j) (hH : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) εseed 0 H)
    (c h : Fin N) (hh : h ≠ c) (hδ : 0 < δ) (hD : 0 < D)
    (hmargin : B.allowance < α)
    (hdrive : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i| ≤ B.E)
    (hcalendar : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H,
      fadingInput c D δ t = fun i =>
        (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i)
    (hentry : ∀ (_ω : Ω) i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i -
      (supportLossQuery F.activity c D δ H.coe_nonneg).y 0 i| + εseed ≤ B.E₀)
    (A : Set Ω) (hA : MeasurableSet[C.ground.filtration S] A)
    (hp : pform ≤ C.ground.μ.real A) (hseed : A ≤ᵐ[C.ground.μ] seedEvent C y εseed)
    (hpform : 0 < pform) (hpquery : queryFailure N H sx sW B.bx B.bW 0 < 1) :
    SupportLossFacts N ∧
    (∀ t i, |fadingInput c D δ t i - 0| ≤ D * Real.exp (-δ * t)) ∧
    (∀ i, Tendsto (fun t => fadingInput c D δ t i) atTop (𝓝 0)) ∧
    rest F.activity (0 : Fin N → Fin N → ℝ) (zero_bank_contracts _) 0 = 0 ∧
    0 < pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ∧
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y εseed ∧
        ReadResult (postSeedPath C ω)
          (supportLossQuery F.activity c D δ H.coe_nonneg).y H B.allowance α ∧
        (∀ t ∈ Icc (0 : ℝ) H,
          mindActivity ((postSeedPath C ω).state t) h < α) ∧
        firstContact (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = none} :=
  ⟨support_loss_facts, support_loss_read_price C F hd y s hs hload hH hx hW B c h hh
    hδ hD hmargin hdrive hcalendar hentry A hA hp hseed hpform hpquery⟩

end
end MindFormal.A881MovingReturn

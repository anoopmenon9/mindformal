import MindTag
import MindFormal.Run.A881MovingReturn.MovingPrice
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped NNReal
variable {N n : ℕ} {T : Type*} [Fintype T]
  {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- 11.8.4, L887. R12d for every positive fading rate, its exact convolution,
min(a,δ) half-rate prefactor and explicit logarithmic finite horizon.
The strict limiting margin and LIVE horizon-dependent native R5 error,
continuing writes, original innovations and actual calendar remain
conditions at the chosen H. The vanishing-prefactor H=0 native read is
included separately, with the same entry and error certificate. -/
@[clause "11.8" 4]
theorem result_11_8_4_L887 (C : ConstantSetting S Ω N n T Unit)
    (F : FormationPlan N n T) (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {εseed pform sx sW α ε δ D : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hL : ∀ v j, C.loading v j = s j * v j) (hHpos : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) εseed G H)
    (R : Ω → FrozenQuery F.activity G H) (eLim : Fin N → ℝ)
    (hδ : 0 < δ) (hD : 0 ≤ D) (hε : 0 < ε)
    (he : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(R ω).e t i - eLim i| ≤ F.activity.σ * D * Real.exp (-δ * t))
    (horizon : ∀ ω, clearanceHorizon (min (F.activity.ν * (1 - bankL F.activity G)) δ)
      (‖(R ω).y 0 - rest F.activity G B.contraction eLim‖ +
        2 * (F.activity.ν * ((N + 1) * D)) /
        (Real.exp 1 * min (F.activity.ν * (1 - bankL F.activity G)) δ)) ε ≤ H)
    (h : Fin N) (hroot : α + 2 * ε < rest F.activity G B.contraction eLim h)
    (herror : B.allowance < ε)
    (hdrive : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i| ≤ B.E)
    (hcalendar : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H,
      (R ω).e t = fun i => (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i)
    (hentry : ∀ ω i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i - (R ω).y 0 i| + εseed ≤ B.E₀)
    (A : Set Ω) (hA : MeasurableSet[C.ground.filtration S] A)
    (hp : pform ≤ C.ground.μ.real A) (hseed : A ≤ᵐ[C.ground.μ] seedEvent C y εseed) :
    LagFormulaFacts ∧
    ZeroHorizonReadFacts N n T ∧
    (∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ‖(R ω).y t - rest F.activity G B.contraction eLim‖ ≤
      lag (F.activity.ν * (1 - bankL F.activity G)) δ
        ‖(R ω).y 0 - rest F.activity G B.contraction eLim‖
        (F.activity.ν * ((N + 1) * D)) t) ∧
    (∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ‖(R ω).y t - rest F.activity G B.contraction eLim‖ ≤
      (‖(R ω).y 0 - rest F.activity G B.contraction eLim‖ +
        2 * (F.activity.ν * ((N + 1) * D)) /
        (Real.exp 1 * min (F.activity.ν * (1 - bankL F.activity G)) δ)) *
      Real.exp (-min (F.activity.ν * (1 - bankL F.activity G)) δ * t / 2)) ∧
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y εseed ∧
        ReadResult (postSeedPath C ω) (R ω).y H B.allowance α ∧
        α < mindActivity ((postSeedPath C ω).state H) h ∧
        ∃ τ ≤ (H : ℝ), firstContact
          (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ} :=
  ⟨lag_formula_facts, zero_horizon_read_facts,
    limiting_root_read_price C F hd y s hs hL hHpos hx hW G B R eLim hδ hD hε
      he horizon h hroot herror hdrive hcalendar hentry A hA hp hseed⟩

end
end MindFormal.A881MovingReturn

import MindTag
import MindFormal.Run.A881MovingReturn.MovingShare
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped NNReal
variable {N n : ℕ} {T : Type*} [Fintype T]
  {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- 11.8.3, L887. R12a--c: exact resonant/nonresonant moving-rest lag for every
positive fading rate, complete etaTwo and native error on the original
Brownian ground. Both the Phi and sharper exact-rest read tests are
available. Absolute continuity and the a.e. input derivative envelope are
primitive calendar regularity; the rest derivative and lag are derived. -/
@[clause "11.8" 3]
theorem result_11_8_3_L887 (C : ConstantSetting S Ω N n T Unit)
    (F : FormationPlan N n T) (hdF : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {εseed pform sx sW α δ D : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hload : ∀ v j, C.loading v j = s j * v j) (hH : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) εseed G H)
    (R : Ω → FrozenQuery F.activity G H) (hδ : 0 < δ) (hD : 0 ≤ D)
    (he : ∀ ω, AbsolutelyContinuousOnInterval (R ω).e 0 H) (e' : Ω → ℝ → Fin N → ℝ)
    (hd : ∀ ω, ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) H → HasDerivAt (R ω).e (e' ω t) t ∧
      ‖e' ω t‖ ≤ F.activity.σ * δ * D * Real.exp (-δ * t))
    (v : ℝ → Fin N → ℝ) (hv : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ v t i)
    (hev : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, (R ω).e t = fun i => F.activity.σ * v t i)
    (h : Fin N) (hh : ∀ t ∈ Icc (0 : ℝ) H, v t h = 0)
    (hmargin : ∀ ω, α + etaTwo F.activity G + rootLag F.activity G B.contraction (R ω) δ D H +
      B.allowance < twoStageShare F.activity G (v H) h ∨
      α + rootLag F.activity G B.contraction (R ω) δ D H + B.allowance <
        rest F.activity G B.contraction ((R ω).e H) h)
    (hdrive : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i| ≤ B.E)
    (hcalendar : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H,
      (R ω).e t = fun i => (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i)
    (hentry : ∀ ω i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i - (R ω).y 0 i| + εseed ≤ B.E₀)
    (A : Set Ω) (hA : MeasurableSet[C.ground.filtration S] A)
    (hp : pform ≤ C.ground.μ.real A) (hseed : A ≤ᵐ[C.ground.μ] seedEvent C y εseed) :
    LagFormulaFacts ∧
    (∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ‖(R ω).y t - rest F.activity G B.contraction ((R ω).e t)‖ ≤
      rootLag F.activity G B.contraction (R ω) δ D t) ∧
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y εseed ∧
        ReadResult (postSeedPath C ω) (R ω).y H B.allowance α ∧
        (∀ t ∈ Icc (0 : ℝ) H,
          |mindActivity ((postSeedPath C ω).state t) h - twoStageShare F.activity G (v t) h| ≤
            etaTwo F.activity G + rootLag F.activity G B.contraction (R ω) δ D t + B.allowance) ∧
        α < mindActivity ((postSeedPath C ω).state H) h ∧
        ∃ τ ≤ (H : ℝ), firstContact
          (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ} :=
  ⟨lag_formula_facts,
    moving_share_read_price C F hdF y s hs hload hH hx hW G B R hδ hD he e' hd
      v hv hev h hh hmargin hdrive hcalendar hentry A hA hp hseed⟩

end
end MindFormal.A881MovingReturn

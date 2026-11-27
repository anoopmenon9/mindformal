import MindTag
import MindFormal.Run.A881MovingReturn.FixedSupportRead
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped NNReal
variable {N n : ℕ} {T : Type*} [Fintype T] {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- 11.8.2, L887. R12 for every positive fading rate, identified with
the full frozen comparison through its actual numerator/pool profile.
The enlarged horizon uses the complete LIVE R5 certificate, its strict
caps, continuing writes, original x/W excursion bill, actual q/calendar
and all first-contact brackets. A past certified acquired endpoint pays
pform once; its conditional training failure is zero. No existence of
the horizon-dependent feasibility conditions is asserted. The complete
public signature is the checked `fixed_support_read_price` interface. -/
@[clause "11.8" 2]
theorem result_11_8_2_L887 (C : ConstantSetting S Ω N n T Unit)
    (F₀ : FormationPlan N n T) (hd : C.deterministic.data = F₀.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {εseed pform sx sW α ε : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hL : ∀ v j, C.loading v j = s j * v j) (hHpos : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F₀ (y ⟨S, S.coe_nonneg, le_rfl⟩) εseed G H)
    (R : Ω → FrozenQuery F₀.activity G H) (F : FixedSupport) (h : Fin N)
    (profile : ∀ ω, SupportProfile F₀.activity G (R ω) F h)
    (hα : 0 < α) (hε : 0 < ε) (hslack : 0 < F.slack (α + 2 * ε))
    (hy : ∀ ω, 0 ≤ (R ω).y 0 h) (hH : (H : ℝ) = F.horizon F₀.activity.ν α ε)
    (herror : B.allowance < ε)
    (hdrive : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).input t i + F₀.d * (postSeedPath C ω).pulse t i| ≤ B.E)
    (hcalendar : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H,
      (R ω).e t = fun i => (postSeedPath C ω).input t i + F₀.d * (postSeedPath C ω).pulse t i)
    (hentry : ∀ ω i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i - (R ω).y 0 i| + εseed ≤ B.E₀)
    (A : Set Ω) (hA : MeasurableSet[C.ground.filtration S] A)
    (hp : pform ≤ C.ground.μ.real A) (hseed : A ≤ᵐ[C.ground.μ] seedEvent C y εseed) :
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y εseed ∧
        ReadResult (postSeedPath C ω) (R ω).y H B.allowance α ∧
        α < mindActivity ((postSeedPath C ω).state H) h ∧
        ∃ τ ≤ (H : ℝ), firstContact
          (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ} :=
  fixed_support_read_price C F₀ hd y s hs hL hHpos hx hW G B R F h profile
    hα hε hslack hy hH herror hdrive hcalendar hentry A hA hp hseed

end
end MindFormal.A881MovingReturn

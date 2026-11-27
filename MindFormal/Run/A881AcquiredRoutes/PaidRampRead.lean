import MindFormal.Run.A881AcquiredRoutes.RampPastSeed
import MindFormal.Run.A881AcquiredRoutes.QueryRead
set_option linter.style.header false

/-! One calculated R9 bank and its paid original-noise formation event
feed the separately paid R5 comparison. The printed same-calendar
qualification remains explicit; this is not a native forward-return or
endogenous-access existence theorem. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0} {N n : ℕ}
  {T : Type*} [Fintype T]

theorem FormationPlan.paid_ramp_read (F : FormationPlan N n T)
    (C : ConstantSetting S Ω N n T Unit) (hS : 0 < S) (hH : 0 < H)
    (hd : C.deterministic.data = F.data) (hstart : C.start.val = 0)
    (hu : ∀ t ∈ Icc (0 : ℝ) S, C.input t = F.U)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hload : ∀ v j, C.loading v j = s j * v j)
    (α ι ω : ℝ) (outputs : Fin N → Bool)
    (hread : ∀ c (z : PhysicalState N n T Unit) i, C.deterministic.guard c z i =
      if c then min (mindActivity z.val i - α) (mindActivity z.val i - ι)
        else if outputs i then mindActivity z.val i - ω else -1)
    {A b clearance sx sW : ℝ} (ha : ∀ i, F.a i ≤ A)
    (hb : 0 < b) (hc : 0 < clearance)
    (hι : A + clearance < ι) (hω : A + clearance < ω)
    (hclose : formationError C F.path clearance b < clearance)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (F.state S) (formationError C F.path clearance b) G H)
    (R : Ω → FrozenQuery F.activity G H)
    (hdrive : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i| ≤ B.E)
    (hcalendar : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H,
      (R ω).e t = fun i => (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i)
    (hentry : ∀ ω i, |mindActivity (F.state S) i - (R ω).y 0 i| +
      formationError C F.path clearance b ≤ B.E₀) :
    0 < seedPrice (S : ℝ) b s (F.energy S s) ∧
      seedPrice (S : ℝ) b s (F.energy S s) *
        (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
          {ω | ω ∈ seedEvent C F.path (formationError C F.path clearance b) ∧
            ReadResult (postSeedPath C ω) (R ω).y H B.allowance α} := by
  obtain ⟨hp, event, hevent, hprice, hseed⟩ := F.seed_past_price C hS hd hstart hu
    s hs hload α ι ω outputs hread ha hb hc hι hω hclose
  refine ⟨hp, ?_⟩
  exact native_acquired_read_price C F hd F.path s hs hload hH hx hW G B R
    hdrive hcalendar hentry event hevent hprice hseed

end
end MindFormal.A881AcquiredRoutes

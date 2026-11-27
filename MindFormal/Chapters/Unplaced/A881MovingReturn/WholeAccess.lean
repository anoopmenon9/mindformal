import MindTag
import MindFormal.Run.A881MovingReturn.WholeAccess
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped BigOperators NNReal
variable {N n : ℕ} {T : Type*} [Fintype T]
  {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- 11.8.5, L887. A whole already acquired by the full-II continuous
ramp has calculated bidirectional links. The positive original-source
formation price is paid before its actual same-calendar R5 read. Port
membership is derived from actual positive sensed input and off-port
zeros. Exact logarithmic band preparation, continuous native activity,
a first root from below, native entry links, joint retention through the
last arrival and its spread, finite-error positive-bar capacity and the
zero-bar entry qualification are all retained. No correctness, felt Aha,
or semantic selection of a predesignated whole is asserted. -/
@[clause "11.8" 5]
theorem result_11_8_5_L887 (F : FormationPlan N n T)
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
      formationError C F.path clearance b ≤ B.E₀)
    (h : Fin N) (members ports : Finset (Fin N)) (hunfed : h ∉ F.presented)
    (hh : 0 < F.a h) (hm : ∀ j ∈ members, 0 < F.a j)
    (hbank : G = mindRelation (F.state S))
    (hlinks : ∀ j ∈ members, formationError C F.path clearance b < min (G h j) (G j h))
    {z total ε : ℝ} (profile : ∀ ω, HeldWholeProfile F.activity G (R ω) h z total)
    (hε : 0 < ε) (hεα : ε < α) (hclear : α + ε < heldWholeTarget F.activity z total)
    (hband : (H : ℝ) = bandDuration F.activity.ν (heldWholeTarget F.activity z total) α ε)
    (henter : ∀ ω, (R ω).y 0 h = α - ε) (herror : B.allowance < ε)
    (hports : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ∀ i, i ∉ ports → (postSeedPath C ω).input t i = 0)
    (hsensed : ∀ ω, 0 < (postSeedPath C ω).input 0 h)
    (hquery : queryFailure N H sx sW B.bx B.bW 0 < 1) :
    WholeReadFacts N n T ∧ F.U h = 0 ∧
    (∀ j ∈ members, 0 < G h j ∧ 0 < G j h) ∧
    0 < bandDuration F.activity.ν (heldWholeTarget F.activity z total) α ε ∧
    (∀ ω, 0 ≤ (R ω).y 0 h) ∧
    (∀ ω, (R ω).y H h = α + ε) ∧
    (∀ ω, ∀ t ∈ Ico (0 : ℝ) H, α - ε ≤ (R ω).y t h ∧ (R ω).y t h < α + ε) ∧
    0 < seedPrice (S : ℝ) b s (F.energy S s) ∧
    0 < seedPrice (S : ℝ) b s (F.energy S s) *
      (1 - queryFailure N H sx sW B.bx B.bW 0) ∧
    seedPrice (S : ℝ) b s (F.energy S s) *
      (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
        {ω | ω ∈ seedEvent C F.path (formationError C F.path clearance b) ∧
          ReadResult (postSeedPath C ω) (R ω).y H B.allowance α ∧
          h ∈ ports ∧
          (∀ j ∈ members, 0 < mindRelation ((postSeedPath C ω).state 0) h j ∧
            0 < mindRelation ((postSeedPath C ω).state 0) j h) ∧
          Continuous (fun t => mindActivity ((postSeedPath C ω).state t) h) ∧
          α < mindActivity ((postSeedPath C ω).state H) h ∧
          ∃ τ > 0, τ ≤ (H : ℝ) ∧
            firstContact (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ ∧
            mindActivity ((postSeedPath C ω).state τ) h = α ∧
            ∀ t ∈ Icc (0 : ℝ) H, t < τ →
              mindActivity ((postSeedPath C ω).state t) h < α} :=
  paid_whole_read_price F C hS hH hd hstart hu s hs hload α ι ω outputs
    hread ha hb hc hι hω hclose hx hW G B R hdrive hcalendar hentry h members ports
    hunfed hh hm hbank hlinks profile hε hεα hclear hband henter herror hports hsensed hquery

end
end MindFormal.A881MovingReturn

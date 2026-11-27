import MindFormal.Run.A881AcquiredRoutes.ReadCertificate
set_option linter.style.header false

/-! Original-source formation and R5 are paid as successive events.
The comparison may read the actual native pulse calendar; it never assigns
a desired winner calendar. Strict margins and first-contact brackets are
consequences of the derived full-path error, not hypotheses of success. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory AccessibleOutcome CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0} {N n : ℕ}
  {T : Type*} [Fintype T]

structure ReadResult (P : SharpPath N n T Unit) (R : C(ℝ, Fin N → ℝ))
    (H ε α : ℝ) : Prop where
  tracking : ∀ t ∈ Icc 0 H, ∀ i, |mindActivity (P.state t) i - R t i| ≤ ε
  above : ∀ t ∈ Icc 0 H, ∀ i, α + ε < R t i → α < mindActivity (P.state t) i
  below : ∀ t ∈ Icc 0 H, ∀ i, R t i + ε < α → mindActivity (P.state t) i < α
  first : ∀ i,
    (∀ τ, firstContact (fun t => mindActivity (P.state t) i - α) H = some τ →
      ∃ l ≤ τ, firstContact (fun t => R t i - (α - ε)) H = some l) ∧
    (∀ u, firstContact (fun t => R t i - (α + ε)) H = some u →
      ∃ τ ≤ u, firstContact (fun t => mindActivity (P.state t) i - α) H = some τ)

theorem read_result (P : SharpPath N n T Unit) (R : C(ℝ, Fin N → ℝ)) {H ε α : ℝ}
    (he : ∀ t ∈ Icc 0 H, ∀ i, |mindActivity (P.state t) i - R t i| ≤ ε) :
    ReadResult P R H ε α where
  tracking := he
  above t ht i := read_above (he t ht i)
  below t ht i := read_below (he t ht i)
  first i := read_first_brackets ((continuous_apply _).comp P.state.continuous)
    ((continuous_apply i).comp R.continuous) (fun t ht => he t ht i)

theorem native_acquired_read_price (C : ConstantSetting S Ω N n T Unit)
    (F : FormationPlan N n T) (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {ε pform sx sW α : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hL : ∀ v j, C.loading v j = s j * v j) (hH : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) ε G H)
    (R : Ω → FrozenQuery F.activity G H)
    (hdrive : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i| ≤ B.E)
    (hcalendar : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H,
      (R ω).e t = fun i => (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i)
    (hentry : ∀ ω i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i - (R ω).y 0 i| + ε ≤ B.E₀)
    (A : Set Ω) (hA : MeasurableSet[C.ground.filtration S] A)
    (hp : pform ≤ C.ground.μ.real A) (hseed : A ≤ᵐ[C.ground.μ] seedEvent C y ε) :
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y ε ∧ ReadResult (postSeedPath C ω) (R ω).y H B.allowance α} := by
  let := C.ground.probability
  have hprice := native_future_query_price C.ground S H hH s hs
    B.activity_noise_positive B.relation_noise_positive hx hW A hA hp
  have hsub : A ∩ futureReadNoise C H s B.bx B.bW ≤ᵐ[C.ground.μ]
      {ω | ω ∈ seedEvent C y ε ∧ ReadResult (postSeedPath C ω) (R ω).y H B.allowance α} := by
    filter_upwards [hseed, future_native_noise C s hL H B.bx B.bW] with ω hseed hn hω
    have hse := hseed hω.1
    have hno := hn hω.2
    refine ⟨hse, read_result _ _ ?_⟩
    exact B.tracking (postSeedPath C ω) hd (seed_endpoint C y hse)
      (hdrive ω) hno.1 hno.2 (R ω) (hcalendar ω) (hentry ω)
  exact hprice.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))

end
end MindFormal.A881AcquiredRoutes

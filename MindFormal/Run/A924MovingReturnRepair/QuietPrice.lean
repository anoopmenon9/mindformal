import MindFormal.Run.A924MovingReturnRepair.QuietFocus
set_option linter.style.header false

/-! One deterministic comparison on the printed calendar. The input part
of the calendar identity is required only on the formation event and the
future innovation tube, almost surely; the attention part is derived there
by a pathwise discharge. Formation is paid once, then the R5 tube. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A924MovingReturnRepair
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0} {N n : ℕ}
  {T : Type*} [Fintype T]

/-- R5 with one deterministic comparison R. On the paid formation event and
the future innovation tube the actual input is R's calendar (almost surely),
and the pathwise discharge `hquiet` removes every focus pulse there; the
complete calendar identity is then derived on that event, not assumed on
every path. The full native error and its brackets follow at price
pform(1 − p_query). -/
theorem tube_read_price (C : ConstantSetting S Ω N n T Unit)
    (F : FormationPlan N n T) (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {ε pform sx sW α : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hL : ∀ v j, C.loading v j = s j * v j) (hH : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) ε G H)
    (R : FrozenQuery F.activity G H)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.e t i| ≤ B.E)
    (hinput : ∀ᵐ ω ∂C.ground.μ, ω ∈ seedEvent C y ε → ω ∈ futureReadNoise C H s B.bx B.bW →
      ∀ t ∈ Icc (0 : ℝ) H, (postSeedPath C ω).input t = R.e t)
    (hquiet : ∀ ω, ω ∈ seedEvent C y ε →
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |(postSeedPath C ω).driver t.toNNReal (.inr (.inl i))| ≤ B.bx) →
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i j,
        |(postSeedPath C ω).driver t.toNNReal (.inl (i, j))| ≤ B.bW) →
      (∀ t ∈ Icc (0 : ℝ) H, (postSeedPath C ω).input t = R.e t) →
      ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (postSeedPath C ω).pulse t i = 0)
    (hentry : ∀ i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i - R.y 0 i| + ε ≤ B.E₀)
    (A : Set Ω) (hA : MeasurableSet[C.ground.filtration S] A)
    (hp : pform ≤ C.ground.μ.real A) (hseed : A ≤ᵐ[C.ground.μ] seedEvent C y ε) :
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y ε ∧
        (∀ t ∈ Icc (0 : ℝ) H, R.e t = fun i =>
          (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i) ∧
        ReadResult (postSeedPath C ω) R.y H B.allowance α} := by
  let := C.ground.probability
  have hprice := native_future_query_price C.ground S H hH s hs
    B.activity_noise_positive B.relation_noise_positive hx hW A hA hp
  have hsub : A ∩ futureReadNoise C H s B.bx B.bW ≤ᵐ[C.ground.μ]
      {ω | ω ∈ seedEvent C y ε ∧
        (∀ t ∈ Icc (0 : ℝ) H, R.e t = fun i =>
          (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i) ∧
        ReadResult (postSeedPath C ω) R.y H B.allowance α} := by
    filter_upwards [hseed, future_native_noise C s hL H B.bx B.bW, hinput]
      with ω hseed hn hi hω
    have hse := hseed hω.1
    have hno := hn hω.2
    have hin := hi hse hω.2
    have hq := hquiet ω hse hno.1 hno.2 hin
    have hcal : ∀ t ∈ Icc (0 : ℝ) H, R.e t = fun i =>
        (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i := by
      intro t ht
      funext i
      rw [hq t ht i, mul_zero, add_zero, hin t ht]
    refine ⟨hse, hcal, read_result _ _ ?_⟩
    exact B.tracking (postSeedPath C ω) hd (seed_endpoint C y hse)
      (fun t ht i => by rw [← congrFun (hcal t ht) i]; exact hdrive t ht i)
      hno.1 hno.2 R hcal hentry
  exact hprice.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))

end
end MindFormal.A924MovingReturnRepair

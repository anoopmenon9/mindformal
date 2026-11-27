import MindTag
import MindFormal.Run.A881MovingReturn.MovingPrice
import MindFormal.Run.A934QuietAlternative.EitherQuiet
set_option linter.style.header false

namespace MindFormal.A934QuietAlternative
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
  A881MovingReturn A924MovingReturnRepair
open scoped NNReal
variable {N n : ℕ} {T : Type*} [Fintype T] {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- 11.8.4, L934 (S932's repair of L924). R12d for every positive fading
rate on one deterministic comparison R whose input fades to its limit:
the exact convolution, the min(a,δ) half-rate prefactor and the explicit
logarithmic horizon; a strict limiting margin and the live R5 error below ε
at that horizon give native awareness at the read. The actual input is R's
calendar on the paid formation event and the future innovation tube
(almost surely); there either the activity cap keeping Y below ι, or a
level below which the focus guard is negative with every comparison plus
the allowance below it, removes every focus pulse, so the calendar identity
is derived on that event. The vanishing-prefactor H=0 native read is
included separately. -/
@[clause "11.8" 4]
theorem result_11_8_4_L934 (C : ConstantSetting S Ω N n T Unit)
    (F : FormationPlan N n T) (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {εseed pform sx sW α ε δ D : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hL : ∀ v j, C.loading v j = s j * v j) (hHpos : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) εseed G H)
    (R : FrozenQuery F.activity G H) (eLim : Fin N → ℝ)
    (hδ : 0 < δ) (hD : 0 ≤ D) (hε : 0 < ε)
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |R.e t i - eLim i| ≤ F.activity.σ * D * Real.exp (-δ * t))
    (horizon : clearanceHorizon (min (F.activity.ν * (1 - bankL F.activity G)) δ)
      (‖R.y 0 - rest F.activity G B.contraction eLim‖ +
        2 * (F.activity.ν * ((N + 1) * D)) /
        (Real.exp 1 * min (F.activity.ν * (1 - bankL F.activity G)) δ)) ε ≤ H)
    (h : Fin N) (hroot : α + 2 * ε < rest F.activity G B.contraction eLim h)
    (herror : B.allowance < ε)
    (hquiet : (∀ z : NativeReadState n T, z.val.1 < B.X →
        C.mind.reads.attention z < C.mind.reads.attentionBar) ∨
      ∃ level : ℝ, (∀ (z : PhysicalState N n T Unit) i, mindActivity z.val i < level →
          C.mind.reads.guards true z i < 0) ∧
        ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.y t i + B.allowance < level)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.e t i| ≤ B.E)
    (hinput : ∀ᵐ ω ∂C.ground.μ, ω ∈ seedEvent C y εseed →
      ω ∈ futureReadNoise C H s B.bx B.bW →
      ∀ t ∈ Icc (0 : ℝ) H, (postSeedPath C ω).input t = R.e t)
    (hentry : ∀ i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i - R.y 0 i| + εseed ≤ B.E₀)
    (A : Set Ω) (hA : MeasurableSet[C.ground.filtration S] A)
    (hp : pform ≤ C.ground.μ.real A) (hseed : A ≤ᵐ[C.ground.μ] seedEvent C y εseed) :
    LagFormulaFacts ∧
    ZeroHorizonReadFacts N n T ∧
    (∀ t ∈ Icc (0 : ℝ) H, ‖R.y t - rest F.activity G B.contraction eLim‖ ≤
      lag (F.activity.ν * (1 - bankL F.activity G)) δ
        ‖R.y 0 - rest F.activity G B.contraction eLim‖
        (F.activity.ν * ((N + 1) * D)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) H, ‖R.y t - rest F.activity G B.contraction eLim‖ ≤
      (‖R.y 0 - rest F.activity G B.contraction eLim‖ +
        2 * (F.activity.ν * ((N + 1) * D)) /
        (Real.exp 1 * min (F.activity.ν * (1 - bankL F.activity G)) δ)) *
      Real.exp (-min (F.activity.ν * (1 - bankL F.activity G)) δ * t / 2)) ∧
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y εseed ∧
        (∀ t ∈ Icc (0 : ℝ) H, R.e t = fun i =>
          (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i) ∧
        ReadResult (postSeedPath C ω) R.y H B.allowance α ∧
        α < mindActivity ((postSeedPath C ω).state H) h ∧
        ∃ τ ≤ (H : ℝ), firstContact
          (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ} := by
  let := C.ground.probability
  refine ⟨lag_formula_facts, zero_horizon_read_facts,
    limiting_root_bound F.activity G B.contraction R eLim H.coe_nonneg hD he,
    limiting_root_half_rate F.activity G B.contraction R eLim H.coe_nonneg hδ hD he, ?_⟩
  have hp' := tube_read_price C F hd y (α := α) s hs hL hHpos hx hW G B R hdrive hinput
    (either_quiet_pulse C F hd y G B R hdrive hentry hquiet) hentry A hA hp hseed
  apply hp'.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  have hb := limiting_root_clearance F.activity G B.contraction R eLim
    H.coe_nonneg hδ hD hε he horizon h hroot
  have hm : α + B.allowance < R.y H h := by linarith
  have hh := hω.2.2.above H ⟨H.coe_nonneg, le_rfl⟩ h hm
  refine ⟨hω.1, hω.2.1, hω.2.2, hh, ?_⟩
  exact firstContact_by
    (((continuous_apply _).comp (postSeedPath C ω).state.continuous).sub continuous_const)
    ⟨H.coe_nonneg, le_rfl⟩ (sub_nonneg.mpr hh.le)

end
end MindFormal.A934QuietAlternative

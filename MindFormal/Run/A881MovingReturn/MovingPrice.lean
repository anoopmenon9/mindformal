import MindFormal.Run.A881MovingReturn.MovingRead
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped NNReal
variable {N n : ℕ} {T : Type*} [Fintype T]
  {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

theorem limiting_root_half_rate (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) {H δ D : ℝ} (R : FrozenQuery p G H)
    (eLim : Fin N → ℝ) (hH : 0 ≤ H) (hδ : 0 < δ) (hD : 0 ≤ D)
    (he : ∀ t ∈ Icc 0 H, ∀ i, |R.e t i - eLim i| ≤ p.σ * D * Real.exp (-δ * t)) :
    ∀ t ∈ Icc 0 H, ‖R.y t - rest p G hL eLim‖ ≤
      (‖R.y 0 - rest p G hL eLim‖ + 2 * (p.ν * ((N + 1) * D)) /
        (Real.exp 1 * min (p.ν * (1 - bankL p G)) δ)) *
      Real.exp (-min (p.ν * (1 - bankL p G)) δ * t / 2) := by
  intro t ht
  exact (limiting_root_bound p G hL R eLim hH hD he t ht).trans
    (lag_le_half_rate (mul_pos p.ν_pos (sub_pos.mpr hL)) hδ (norm_nonneg _)
      (mul_nonneg p.ν_pos.le (mul_nonneg (by positivity) hD)) ht.1)

/-- The all-positive-rate finite horizon is bound to the inherited actual
formation endpoint and original-source native R5 event at precisely H. -/
theorem limiting_root_read_price (C : ConstantSetting S Ω N n T Unit)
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
          (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ} := by
  let := C.ground.probability
  refine ⟨fun ω => limiting_root_bound F.activity G B.contraction (R ω) eLim
    H.coe_nonneg hD (he ω), fun ω => limiting_root_half_rate F.activity G B.contraction (R ω) eLim
    H.coe_nonneg hδ hD (he ω), ?_⟩
  have hp' := native_acquired_read_price C F hd y (α := α) s hs hL hHpos hx hW G B R
    hdrive hcalendar hentry A hA hp hseed
  apply hp'.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  have hb := limiting_root_clearance F.activity G B.contraction (R ω) eLim
    H.coe_nonneg hδ hD hε (he ω) (horizon ω) h hroot
  have hm : α + B.allowance < (R ω).y H h := by linarith
  have hh := hω.2.above H ⟨H.coe_nonneg, le_rfl⟩ h hm
  refine ⟨hω.1, hω.2, hh, ?_⟩
  exact firstContact_by
    (((continuous_apply _).comp (postSeedPath C ω).state.continuous).sub continuous_const)
    ⟨H.coe_nonneg, le_rfl⟩ (sub_nonneg.mpr hh.le)

end
end MindFormal.A881MovingReturn

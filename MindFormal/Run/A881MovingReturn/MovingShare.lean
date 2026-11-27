import MindFormal.Run.A881MovingReturn.MovingLag
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped NNReal
variable {N n : ℕ} {T : Type*} [Fintype T]
  {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

def rootLag (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) {H : ℝ} (R : FrozenQuery p G H) (δ D t : ℝ) : ℝ :=
  lag (p.ν * (1 - bankL p G)) δ ‖R.y 0 - rest p G hL (R.e 0)‖
    ((N + 1) * δ * D / (1 - bankL p G)) t

theorem moving_share_comparison (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) {H δ D : ℝ} (R : FrozenQuery p G H)
    (hH : 0 ≤ H) (hδ : 0 < δ) (hD : 0 ≤ D)
    (he : AbsolutelyContinuousOnInterval R.e 0 H) (e' : ℝ → Fin N → ℝ)
    (hd : ∀ᵐ t ∂volume, t ∈ uIcc 0 H → HasDerivAt R.e (e' t) t ∧
      ‖e' t‖ ≤ p.σ * δ * D * Real.exp (-δ * t))
    (v : ℝ → Fin N → ℝ) (hv : ∀ t ∈ Icc 0 H, ∀ i, 0 ≤ v t i)
    (hev : ∀ t ∈ Icc 0 H, R.e t = fun i => p.σ * v t i)
    (h : Fin N) (hh : ∀ t ∈ Icc 0 H, v t h = 0) :
    ∀ t ∈ Icc 0 H, |R.y t h - twoStageShare p G (v t) h| ≤
      etaTwo p G + rootLag p G hL R δ D t := by
  have hlag := moving_root_lag p G hL R hH hδ hD he e' hd
  intro t ht
  have hb := (norm_le_pi_norm _ h).trans (hlag t ht)
  change |R.y t h - rest p G hL (R.e t) h| ≤ rootLag p G hL R δ D t at hb
  have hs := rest_two_stage p G hL (v t) (hv t ht) h (hh t ht)
  rw [← hev t ht] at hs
  exact (abs_sub_le _ (rest p G hL (R.e t) h) _).trans (by
    have he' := add_le_add hb hs
    simpa only [add_comm] using he')

/-- R12a--c with the complete R5 native error and original-source price.
All three etaTwo terms are proved from I, not calibration premises. -/
theorem moving_share_read_price (C : ConstantSetting S Ω N n T Unit)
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
          (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ} := by
  let := C.ground.probability
  refine ⟨fun ω => moving_root_lag F.activity G B.contraction (R ω) H.coe_nonneg
    hδ hD (he ω) (e' ω) (hd ω), ?_⟩
  have hp' := native_acquired_read_price C F hdF y (α := α) s hs hload hH hx hW G B R
    hdrive hcalendar hentry A hA hp hseed
  apply hp'.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  have hcomp := moving_share_comparison F.activity G B.contraction (R ω) H.coe_nonneg
    hδ hD (he ω) (e' ω) (hd ω) v hv (hev ω) h hh
  have herr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      |mindActivity ((postSeedPath C ω).state t) h - twoStageShare F.activity G (v t) h| ≤
        etaTwo F.activity G + rootLag F.activity G B.contraction (R ω) δ D t + B.allowance := by
    exact (abs_sub_le _ ((R ω).y t h) _).trans
      ((add_le_add (hω.2.tracking t ht h) (hcomp t ht)).trans_eq (by ring))
  have hroot := herr H ⟨H.coe_nonneg, le_rfl⟩
  have hhit : α < mindActivity ((postSeedPath C ω).state H) h := by
    have hlo := (abs_le.mp hroot).1
    rcases hmargin ω with hPhi | hRest
    · linarith
    · have hlag := moving_root_lag F.activity G B.contraction (R ω) H.coe_nonneg
        hδ hD (he ω) (e' ω) (hd ω) H ⟨H.coe_nonneg, le_rfl⟩
      have hc := (norm_le_pi_norm
        ((R ω).y H - rest F.activity G B.contraction ((R ω).e H)) h).trans hlag
      have hR := (abs_le.mp hc).1
      have hx := (abs_le.mp (hω.2.tracking H ⟨H.coe_nonneg, le_rfl⟩ h)).1
      change -rootLag F.activity G B.contraction (R ω) δ D H ≤
        (R ω).y H h - rest F.activity G B.contraction ((R ω).e H) h at hR
      linarith
  refine ⟨hω.1, hω.2, herr, hhit, ?_⟩
  exact firstContact_by
    (((continuous_apply _).comp (postSeedPath C ω).state.continuous).sub continuous_const)
    ⟨H.coe_nonneg, le_rfl⟩ (sub_nonneg.mpr hhit.le)

end
end MindFormal.A881MovingReturn

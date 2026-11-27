import MindTag
import MindFormal.Run.A881MovingReturn.MovingShare
import MindFormal.Run.A934QuietAlternative.EitherQuiet
set_option linter.style.header false

namespace MindFormal.A934QuietAlternative
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
  A881MovingReturn A924MovingReturnRepair
open scoped NNReal
variable {N n : ℕ} {T : Type*} [Fintype T] {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- 11.8.3, L934 (S932's repair of L924). R12a–c for every positive fading
rate on one deterministic acquired-bank comparison R with calendar e = σv:
the exact resonant/nonresonant moving-rest lag Λ, the complete η₂ and the
native error, |x_h − Φ_h| ≤ η₂ + Λ + E_H through the read, with either the
Φ test or the sharper exact-rest test. Absolute continuity and the a.e.
input-derivative envelope are primitive calendar regularity. The actual
input is R's calendar on the paid formation event and the future innovation
tube (almost surely); there either the activity cap keeping Y below ι, or a
level below which the focus guard is negative with every comparison plus
the allowance below it, removes every focus pulse, so the calendar identity
is derived on that event. -/
@[clause "11.8" 3]
theorem result_11_8_3_L934 (C : ConstantSetting S Ω N n T Unit)
    (F : FormationPlan N n T) (hdF : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {εseed pform sx sW α δ D : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hload : ∀ v j, C.loading v j = s j * v j) (hH : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) εseed G H)
    (R : FrozenQuery F.activity G H) (hδ : 0 < δ) (hD : 0 ≤ D)
    (he : AbsolutelyContinuousOnInterval R.e 0 H) (e' : ℝ → Fin N → ℝ)
    (hd : ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) H → HasDerivAt R.e (e' t) t ∧
      ‖e' t‖ ≤ F.activity.σ * δ * D * Real.exp (-δ * t))
    (v : ℝ → Fin N → ℝ) (hv : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ v t i)
    (hev : ∀ t ∈ Icc (0 : ℝ) H, R.e t = fun i => F.activity.σ * v t i)
    (h : Fin N) (hh : ∀ t ∈ Icc (0 : ℝ) H, v t h = 0)
    (hmargin : α + etaTwo F.activity G + rootLag F.activity G B.contraction R δ D H +
      B.allowance < twoStageShare F.activity G (v H) h ∨
      α + rootLag F.activity G B.contraction R δ D H + B.allowance <
        rest F.activity G B.contraction (R.e H) h)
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
    (∀ t ∈ Icc (0 : ℝ) H, ‖R.y t - rest F.activity G B.contraction (R.e t)‖ ≤
      rootLag F.activity G B.contraction R δ D t) ∧
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y εseed ∧
        (∀ t ∈ Icc (0 : ℝ) H, R.e t = fun i =>
          (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i) ∧
        ReadResult (postSeedPath C ω) R.y H B.allowance α ∧
        (∀ t ∈ Icc (0 : ℝ) H,
          |mindActivity ((postSeedPath C ω).state t) h - twoStageShare F.activity G (v t) h| ≤
            etaTwo F.activity G + rootLag F.activity G B.contraction R δ D t + B.allowance) ∧
        α < mindActivity ((postSeedPath C ω).state H) h ∧
        ∃ τ ≤ (H : ℝ), firstContact
          (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ} := by
  let := C.ground.probability
  have hlag := moving_root_lag F.activity G B.contraction R H.coe_nonneg hδ hD he e' hd
  refine ⟨lag_formula_facts, hlag, ?_⟩
  have hp' := tube_read_price C F hdF y (α := α) s hs hload hH hx hW G B R hdrive hinput
    (either_quiet_pulse C F hdF y G B R hdrive hentry hquiet) hentry A hA hp hseed
  apply hp'.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  have hcomp := moving_share_comparison F.activity G B.contraction R H.coe_nonneg
    hδ hD he e' hd v hv hev h hh
  have herr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      |mindActivity ((postSeedPath C ω).state t) h - twoStageShare F.activity G (v t) h| ≤
        etaTwo F.activity G + rootLag F.activity G B.contraction R δ D t + B.allowance :=
    (abs_sub_le _ (R.y t h) _).trans
      ((add_le_add (hω.2.2.tracking t ht h) (hcomp t ht)).trans_eq (by ring))
  have hroot := herr H ⟨H.coe_nonneg, le_rfl⟩
  have hhit : α < mindActivity ((postSeedPath C ω).state H) h := by
    have hlo := (abs_le.mp hroot).1
    rcases hmargin with hPhi | hRest
    · linarith
    · have hc := (norm_le_pi_norm
        (R.y H - rest F.activity G B.contraction (R.e H)) h).trans
          (hlag H ⟨H.coe_nonneg, le_rfl⟩)
      have hR := (abs_le.mp hc).1
      have hxt := (abs_le.mp (hω.2.2.tracking H ⟨H.coe_nonneg, le_rfl⟩ h)).1
      change -rootLag F.activity G B.contraction R δ D H ≤
        R.y H h - rest F.activity G B.contraction (R.e H) h at hR
      linarith
  refine ⟨hω.1, hω.2.1, hω.2.2, herr, hhit, ?_⟩
  exact firstContact_by
    (((continuous_apply _).comp (postSeedPath C ω).state.continuous).sub continuous_const)
    ⟨H.coe_nonneg, le_rfl⟩ (sub_nonneg.mpr hhit.le)

end
end MindFormal.A934QuietAlternative

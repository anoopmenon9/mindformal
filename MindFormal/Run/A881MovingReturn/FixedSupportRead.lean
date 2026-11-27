import MindFormal.Tools.A881MovingReturn.FadingConvolution
import MindFormal.Run.A881AcquiredRoutes.QueryRead
set_option linter.style.header false

/-! The fixed-support comparison is identified from its full numerator
and pool. Its native read pays the inherited original-source R5 budget. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped BigOperators NNReal

variable {N n : ℕ} {T : Type*} [Fintype T]

structure SupportProfile (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    {H : ℝ} (R : FrozenQuery p G H) (F : FixedSupport) (h : Fin N) : Prop where
  floor_eq : F.σ = p.σ
  inhibition_eq : F.g = p.g
  own : ∀ t ∈ Icc 0 H, max (R.e t h + ∑ j, G h j * R.y t j) 0 = F.z
  total : ∀ t ∈ Icc 0 H,
    (∑ i, max (R.e t i + ∑ j, G i j * R.y t j) 0) =
      F.z + F.background + F.persistent + F.D * Real.exp (-F.δ * t)

theorem SupportProfile.target {p : ActivityParameters} {G : Fin N → Fin N → ℝ}
    {H : ℝ} {R : FrozenQuery p G H} {F : FixedSupport} {h : Fin N}
    (P : SupportProfile p G R F h) {t : ℝ} (ht : t ∈ Icc 0 H) :
    queryTarget p.σ p.g G (R.e t) (R.y t) h = F.target t := by
  unfold queryTarget normalizedTarget pool FixedSupport.target FixedSupport.pool FixedSupport.base
  dsimp only
  rw [P.own t ht, P.total t ht, ← P.floor_eq, ← P.inhibition_eq]
  congr 3
  ring

theorem SupportProfile.activity {p : ActivityParameters} {G : Fin N → Fin N → ℝ}
    {H : ℝ} {R : FrozenQuery p G H} {F : FixedSupport} {h : Fin N}
    (P : SupportProfile p G R F h) {t : ℝ} (ht : t ∈ Icc 0 H) :
    R.y t h = expConv p.ν (R.y 0 h) F.target t := by
  rw [R.convolution t ht h, expConv_eq, expConv_eq]
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [uIcc_of_le ht.1] at hs
  rw [P.target ⟨hs.1, hs.2.trans ht.2⟩]

theorem fixed_support_clearance {p : ActivityParameters} {G : Fin N → Fin N → ℝ}
    {H : ℝ} (R : FrozenQuery p G H) (F : FixedSupport) (h : Fin N)
    (P : SupportProfile p G R F h) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hs : 0 < F.slack (α + 2 * ε)) (hentry : 0 ≤ R.y 0 h)
    (hH : H = F.horizon p.ν α ε) :
    0 ≤ H ∧ α + ε ≤ R.y H h := by
  have hr := F.return_bound p.ν_pos hentry hα hε hs
  have hH0 : 0 ≤ H := by simpa only [hH] using hr.1
  refine ⟨hH0, ?_⟩
  rw [P.activity ⟨hH0, le_rfl⟩]
  exact hr.2.trans_eq (congrArg (fun t => expConv p.ν (R.y 0 h) F.target t) hH).symm

/-- A successful R5 tube gives the endpoint hit and the closed first-hit
brackets, including the no-earlier lower comparison bracket. -/
theorem fixed_support_native_read (F₀ : FormationPlan N n T)
    (P : SharpPath N n T Unit) (G : Fin N → Fin N → ℝ) (Q : QueryBudget F₀ P G)
    (R : FrozenQuery F₀.activity G Q.H) (F : FixedSupport) (h : Fin N)
    (profile : SupportProfile F₀.activity G R F h) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hs : 0 < F.slack (α + 2 * ε))
    (hy : 0 ≤ R.y 0 h) (hH : Q.H = F.horizon F₀.activity.ν α ε)
    (hcalendar : ∀ t ∈ Icc 0 Q.H, R.e t = fun i => P.input t i + F₀.d * P.pulse t i)
    (hentry : ∀ i, |mindActivity (P.state 0) i - R.y 0 i| ≤ Q.E₀)
    (herror : Q.allowance < ε) :
    ReadResult P R.y Q.H Q.allowance α ∧ α < mindActivity (P.state Q.H) h ∧
      ∃ τ ≤ Q.H, firstContact (fun t => mindActivity (P.state t) h - α) Q.H = some τ := by
  have hb := fixed_support_clearance R F h profile hα hε hs hy hH
  have hr := read_result P R.y (α := α) (native_query_tracking F₀ P G Q R hcalendar hentry)
  have hm : α + Q.allowance < R.y Q.H h := by linarith [hb.2]
  have hh := hr.above Q.H ⟨Q.horizon_nonnegative, le_rfl⟩ h hm
  refine ⟨hr, hh, ?_⟩
  exact firstContact_by (((continuous_apply _).comp P.state.continuous).sub continuous_const)
    ⟨Q.horizon_nonnegative, le_rfl⟩ (sub_nonneg.mpr hh.le)

variable {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- The original formation event is charged once. This is a full native
query: every writer and value innovation, both clocks and the actual q
remain those of `postSeedPath`. The pool profile is a comparison premise,
not an assumed native success event. -/
theorem fixed_support_read_price (C : ConstantSetting S Ω N n T Unit)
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
          (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ} := by
  let := C.ground.probability
  have hp' := native_acquired_read_price C F₀ hd y (α := α) s hs hL hHpos hx hW G B R
    hdrive hcalendar hentry A hA hp hseed
  apply hp'.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  have hb := fixed_support_clearance (R ω) F h (profile ω) hα hε hslack (hy ω) hH
  have hm : α + B.allowance < (R ω).y H h := by linarith [hb.2]
  have hh := hω.2.above H ⟨H.coe_nonneg, le_rfl⟩ h hm
  refine ⟨hω.1, hω.2, hh, ?_⟩
  exact firstContact_by
    (((continuous_apply _).comp (postSeedPath C ω).state.continuous).sub continuous_const)
    ⟨H.coe_nonneg, le_rfl⟩ (sub_nonneg.mpr hh.le)

end
end MindFormal.A881MovingReturn

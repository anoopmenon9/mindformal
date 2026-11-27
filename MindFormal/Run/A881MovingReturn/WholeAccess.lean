import MindFormal.Run.A881AcquiredRoutes.PaidRampRead
import MindFormal.Run.A881MovingReturn.FixedSupportRead
import MindFormal.Tools.A881AcquiredRoutes.PositiveRamp
import MindFormal.Tools.A881MovingReturn.WholeTiming
import MindFormal.Equations.A881MovingReturn.WholeCapacity
set_option linter.style.header false

/-! Paid preacquired whole, explicit actual sensed ports, complete held
target and continuous band preparation. Neither a semantic label nor a
positive learned edge is used as a supplied successful query. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped BigOperators NNReal
variable {N n : ℕ} {T : Type*} [Fintype T]
  {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

structure WholeReadFacts (N n : ℕ) (T : Type*) [Fintype T] : Prop where
  zero_bar_all : ∀ (I : Type) (x : I → ℝ), (∀ i, 0 ≤ x i) →
    {i | (0 : ℝ) ≤ x i} = Set.univ
  retention : ∀ (members : Finset (Fin N)), members.Nonempty →
    ∀ (τ : Fin N → ℝ) (x : ℝ → Fin N → ℝ) (α H resolution : ℝ),
    (∀ i ∈ members, 0 ≤ τ i ∧ τ i ≤ H) →
    (∀ i ∈ members, ∀ t ∈ Icc (τ i) H, α ≤ x t i) →
    (∀ i ∈ members, ∀ j ∈ members, τ i - τ j ≤ resolution) →
    ∃ last ∈ members, ∃ first ∈ members,
      (∀ i ∈ members, τ first ≤ τ i ∧ τ i ≤ τ last) ∧
      τ last - τ first ≤ resolution ∧ (∀ i ∈ members, α ≤ x (τ last) i)
  capacity : ∀ (σ g : ℝ) (J x : Fin N → ℝ), 0 < σ → (∀ i, 0 ≤ J i) →
    ∀ (members : Finset (Fin N)) (α ε : ℝ), ε < α →
    (∀ i ∈ members, |x i - normalizedTarget σ g J i| ≤ ε) →
    (∀ i ∈ members, α ≤ x i) → (members.card : ℝ) * (g + α - ε) < 1
  zero_bar : ∀ (P : SharpPath N n T Unit) (H : ℝ), 0 ≤ H → ∀ i,
    firstContact (fun t => mindActivity (P.state t) i - 0) H = some 0 ∧
      ∀ t, 0 ≤ mindActivity (P.state t) i
  continuous_activity : ∀ (P : SharpPath N n T Unit) i,
    Continuous (fun t => mindActivity (P.state t) i)

theorem native_whole_facts : WholeReadFacts N n T where
  zero_bar_all I x hx := Set.eq_univ_of_forall hx
  retention members hm τ x α H resolution ht hk hs :=
    joint_retention members hm τ x ht hk hs
  capacity σ g J x hσ hJ members α ε he herr ha :=
    whole_capacity σ g J x hσ hJ members he herr ha
  zero_bar P H hH i := ⟨firstContact_entry
    (((continuous_apply _).comp P.state.continuous).sub continuous_const) hH
      (by
        change 0 ≤ mindActivity (P.state 0) i - 0
        simpa only [sub_zero] using (P.physical 0).1 i), fun t => (P.physical t).1 i⟩
  continuous_activity P i := (continuous_apply _).comp P.state.continuous

def heldWholeTarget (p : ActivityParameters) (z total : ℝ) : ℝ :=
  max (z / (p.σ + total) - p.g) 0

structure HeldWholeProfile (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    {H : ℝ} (R : FrozenQuery p G H) (h : Fin N) (z total : ℝ) : Prop where
  own : ∀ t ∈ Icc 0 H, max (R.e t h + ∑ j, G h j * R.y t j) 0 = z
  full_pool : ∀ t ∈ Icc 0 H, (∑ i, max (R.e t i + ∑ j, G i j * R.y t j) 0) = total

theorem HeldWholeProfile.activity {p : ActivityParameters} {G : Fin N → Fin N → ℝ}
    {H : ℝ} {R : FrozenQuery p G H} {h : Fin N} {z total : ℝ}
    (P : HeldWholeProfile p G R h z total) {t : ℝ} (ht : t ∈ Icc 0 H) :
    R.y t h = expConv p.ν (R.y 0 h) (fun _ => heldWholeTarget p z total) t := by
  rw [R.convolution t ht h, expConv_eq, expConv_eq]
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [queryTarget, normalizedTarget, pool, heldWholeTarget,
    P.own s hsH, P.full_pool s hsH]

omit [Fintype T] in
theorem acquired_whole_links (F : FormationPlan N n T) (hS : 0 < S)
    (h j : Fin N) (hh : 0 < F.a h) (hj : 0 < F.a j) :
    0 < mindRelation (F.state S) h j ∧ 0 < mindRelation (F.state S) j h :=
  ramp_bidirectional F.gain_positive F.beta_positive F.beta_lt_one F.rate_positive
    F.ramp_positive (by exact_mod_cast hS) F.a F.U F.input_nonnegative h j hh hj

theorem paid_whole_read_price (F : FormationPlan N n T)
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
              mindActivity ((postSeedPath C ω).state t) h < α} := by
  let := C.ground.probability
  have htime := cross_band F.activity.ν_pos hε hclear
  have hend (ω : Ω) : (R ω).y H h = α + ε := by
    rw [(profile ω).activity ⟨H.coe_nonneg, le_rfl⟩, henter ω, hband]
    exact htime.2.2.2.1
  have hentrypos (ξ : Ω) : 0 ≤ (R ξ).y 0 h := by rw [henter ξ]; linarith
  have hprefix (ξ : Ω) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) H) :
      α - ε ≤ (R ξ).y t h ∧ (R ξ).y t h < α + ε := by
    rw [(profile ξ).activity ⟨ht.1, ht.2.le⟩, henter ξ]
    apply htime.2.2.2.2 t
    simpa only [← hband] using ht
  have hprice := F.paid_ramp_read C hS hH hd hstart hu s hs hload α ι ω outputs
    hread ha hb hc hι hω hclose hx hW G B R hdrive hcalendar hentry
  refine ⟨native_whole_facts, F.off_zero h hunfed, ?_, htime.1, hentrypos, hend, hprefix, hprice.1,
    mul_pos hprice.1 (sub_pos.mpr hquery), ?_⟩
  · intro j hj
    rw [hbank]
    exact acquired_whole_links F hS h j hh (hm j hj)
  · apply hprice.2.trans
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ξ hξ
    have hport : h ∈ ports := by
      by_contra hn
      have hz := hports ξ 0 ⟨le_rfl, H.coe_nonneg⟩ h hn
      exact (ne_of_gt (hsensed ξ)) hz
    have hactual (j) (hj : j ∈ members) :
        0 < mindRelation ((postSeedPath C ξ).state 0) h j ∧
          0 < mindRelation ((postSeedPath C ξ).state 0) j h := by
      have he := seed_endpoint C F.path hξ.1
      have he₁ := (abs_le.mp (he (.inl (h, j)))).1
      have he₂ := (abs_le.mp (he (.inl (j, h)))).1
      change -formationError C F.path clearance b ≤
        mindRelation ((postSeedPath C ξ).state 0) h j - mindRelation (F.state S) h j at he₁
      change -formationError C F.path clearance b ≤
        mindRelation ((postSeedPath C ξ).state 0) j h - mindRelation (F.state S) j h at he₂
      have hm₁ := (lt_min_iff.mp (hlinks j hj)).1
      have hm₂ := (lt_min_iff.mp (hlinks j hj)).2
      rw [hbank] at hm₁ hm₂
      constructor <;> linarith
    have hcontinuity : Continuous (fun t => mindActivity ((postSeedPath C ξ).state t) h) :=
      (continuous_apply _).comp (postSeedPath C ξ).state.continuous
    have hbelow : mindActivity ((postSeedPath C ξ).state 0) h < α := by
      apply hξ.2.below 0 ⟨le_rfl, H.coe_nonneg⟩ h
      rw [henter ξ]
      linarith
    have hhit : α < mindActivity ((postSeedPath C ξ).state H) h := by
      apply hξ.2.above H ⟨H.coe_nonneg, le_rfl⟩ h
      rw [hend ξ]
      linarith
    obtain ⟨τ, hτH, hτ⟩ := firstContact_by (hcontinuity.sub continuous_const)
      ⟨H.coe_nonneg, le_rfl⟩ (sub_nonneg.mpr hhit.le)
    have hroot := firstContact_root (hcontinuity.sub continuous_const) (sub_neg.mpr hbelow) hτ
    exact ⟨hξ.1, hξ.2, hport, hactual, hcontinuity, hhit, τ, hroot.1, hτH, hτ,
      sub_eq_zero.mp hroot.2.1, fun t ht hb => sub_neg.mp (hroot.2.2.2 t ht hb)⟩

end
end MindFormal.A881MovingReturn

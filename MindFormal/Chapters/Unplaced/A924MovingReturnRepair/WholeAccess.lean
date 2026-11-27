import MindTag
import MindFormal.Run.A881MovingReturn.WholeAccess
import MindFormal.Run.A924MovingReturnRepair.QuietPrice
set_option linter.style.header false

namespace MindFormal.A924MovingReturnRepair
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
  A881MovingReturn
open scoped BigOperators NNReal
variable {N n : ℕ} {T : Type*} [Fintype T] {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- 11.8.5, L924 (S906's repair of L887). A whole already acquired by the
full-II continuous ramp has calculated bidirectional links; the positive
original-source formation price is paid before its R5 read on one
deterministic held-whole comparison R. The actual input is R's calendar on
the paid formation event and the future innovation tube (almost surely);
there ι lies above the band plus the allowance and every other content's
comparison plus the allowance stays below ι, so the actual focus race has
no first event and the calendar identity is derived on that event. Exact
logarithmic band preparation, continuous native activity, a first root
from below, native entry links, joint retention through the last arrival
and its spread, finite-error positive-bar capacity and the zero-bar entry
qualification are retained. A directly presented whole belongs to the
ports (side implication); the cue may also reach h through learned links.
No correctness, felt Aha, or semantic selection of a whole is asserted. -/
@[clause "11.8" 5]
theorem result_11_8_5_L924 (F : FormationPlan N n T)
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
    (R : FrozenQuery F.activity G H)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.e t i| ≤ B.E)
    (hinput : ∀ᵐ ξ ∂C.ground.μ,
      ξ ∈ seedEvent C F.path (formationError C F.path clearance b) →
      ξ ∈ futureReadNoise C H s B.bx B.bW →
      ∀ t ∈ Icc (0 : ℝ) H, (postSeedPath C ξ).input t = R.e t)
    (hentry : ∀ i, |mindActivity (F.state S) i - R.y 0 i| +
      formationError C F.path clearance b ≤ B.E₀)
    (h : Fin N) (members ports : Finset (Fin N)) (hunfed : h ∉ F.presented)
    (hh : 0 < F.a h) (hm : ∀ j ∈ members, 0 < F.a j)
    (hbank : G = mindRelation (F.state S))
    (hlinks : ∀ j ∈ members, formationError C F.path clearance b < min (G h j) (G j h))
    {z total ε : ℝ} (profile : HeldWholeProfile F.activity G R h z total)
    (hε : 0 < ε) (hεα : ε < α) (hclear : α + ε < heldWholeTarget F.activity z total)
    (hband : (H : ℝ) = bandDuration F.activity.ν (heldWholeTarget F.activity z total) α ε)
    (henter : R.y 0 h = α - ε) (herror : B.allowance < ε)
    (hfocus : α + ε + B.allowance < ι)
    (hothers : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, j ≠ h → R.y t j + B.allowance < ι)
    (hquery : queryFailure N H sx sW B.bx B.bW 0 < 1) :
    WholeReadFacts N n T ∧ F.U h = 0 ∧
    (∀ j ∈ members, 0 < G h j ∧ 0 < G j h) ∧
    0 < bandDuration F.activity.ν (heldWholeTarget F.activity z total) α ε ∧
    0 ≤ R.y 0 h ∧ R.y H h = α + ε ∧
    (∀ t ∈ Ico (0 : ℝ) H, α - ε ≤ R.y t h ∧ R.y t h < α + ε) ∧
    0 < seedPrice (S : ℝ) b s (F.energy S s) ∧
    0 < seedPrice (S : ℝ) b s (F.energy S s) *
      (1 - queryFailure N H sx sW B.bx B.bW 0) ∧
    seedPrice (S : ℝ) b s (F.energy S s) *
      (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
        {ξ | ξ ∈ seedEvent C F.path (formationError C F.path clearance b) ∧
          (∀ t ∈ Icc (0 : ℝ) H, R.e t = fun i =>
            (postSeedPath C ξ).input t i + F.d * (postSeedPath C ξ).pulse t i) ∧
          ReadResult (postSeedPath C ξ) R.y H B.allowance α ∧
          (∀ t ∈ Icc (0 : ℝ) H, (∀ i, i ∉ ports → (postSeedPath C ξ).input t i = 0) →
            0 < (postSeedPath C ξ).input t h → h ∈ ports) ∧
          (∀ j ∈ members, 0 < mindRelation ((postSeedPath C ξ).state 0) h j ∧
            0 < mindRelation ((postSeedPath C ξ).state 0) j h) ∧
          Continuous (fun t => mindActivity ((postSeedPath C ξ).state t) h) ∧
          α < mindActivity ((postSeedPath C ξ).state H) h ∧
          ∃ τ > 0, τ ≤ (H : ℝ) ∧
            firstContact (fun t => mindActivity ((postSeedPath C ξ).state t) h - α) H = some τ ∧
            mindActivity ((postSeedPath C ξ).state τ) h = α ∧
            ∀ t ∈ Icc (0 : ℝ) H, t < τ →
              mindActivity ((postSeedPath C ξ).state t) h < α} := by
  let := C.ground.probability
  have htime := cross_band F.activity.ν_pos hε hclear
  have hend : R.y H h = α + ε := by
    rw [profile.activity ⟨H.coe_nonneg, le_rfl⟩, henter, hband]
    exact htime.2.2.2.1
  have hprefix (t : ℝ) (ht : t ∈ Ico (0 : ℝ) H) : α - ε ≤ R.y t h ∧ R.y t h < α + ε := by
    rw [profile.activity ⟨ht.1, ht.2.le⟩, henter]
    apply htime.2.2.2.2 t
    simpa only [← hband] using ht
  have hmargin : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, R.y t j + B.allowance < ι := by
    intro t ht j
    by_cases hj : j = h
    · subst hj
      have hle : R.y t j ≤ α + ε := by
        rcases eq_or_lt_of_le ht.2 with htH | htH
        · rw [htH, hend]
        · exact (hprefix t ⟨ht.1, htH⟩).2.le
      linarith
    · exact hothers t ht j hj
  have hguard : ∀ (z : PhysicalState N n T Unit) i, mindActivity z.val i < ι →
      C.mind.reads.guards true z i < 0 := by
    intro z i hz
    have hg : C.mind.reads.guards true z i = C.deterministic.guard true z i := rfl
    rw [hg, hread]
    simp only [↓reduceIte]
    exact (min_le_right _ _).trans_lt (sub_neg.mpr hz)
  obtain ⟨hpos, event, hevent, hprice, hseed⟩ := F.seed_past_price C hS hd hstart hu
    s hs hload α ι ω outputs hread ha hb hc hι hω hclose
  have hp' := tube_read_price C F hd F.path (α := α) s hs hload hH hx hW G B R hdrive hinput
    (fun ξ hξ hbx hbW hin => margin_quiet_pulse C F hd F.path G B R hguard hdrive hentry
      hmargin hξ hbx hbW hin) hentry event hevent hprice hseed
  refine ⟨native_whole_facts, F.off_zero h hunfed, ?_, htime.1, by rw [henter]; linarith,
    hend, hprefix, hpos, mul_pos hpos (sub_pos.mpr hquery), ?_⟩
  · intro j hj
    rw [hbank]
    exact acquired_whole_links F hS h j hh (hm j hj)
  · apply hp'.trans
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ξ hξ
    have hport (t : ℝ) (_ : t ∈ Icc (0 : ℝ) H)
        (hoff : ∀ i, i ∉ ports → (postSeedPath C ξ).input t i = 0)
        (hsens : 0 < (postSeedPath C ξ).input t h) : h ∈ ports := by
      by_contra hn
      exact (ne_of_gt hsens) (hoff h hn)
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
    have hlo : α - ε + B.allowance < α := by linarith
    have hhi : α + B.allowance < α + ε := by linarith
    have hbelow : mindActivity ((postSeedPath C ξ).state 0) h < α := by
      apply hξ.2.2.below 0 ⟨le_rfl, H.coe_nonneg⟩ h
      rw [henter]
      exact hlo
    have hhit : α < mindActivity ((postSeedPath C ξ).state H) h := by
      apply hξ.2.2.above H ⟨H.coe_nonneg, le_rfl⟩ h
      rw [hend]
      exact hhi
    obtain ⟨τ, hτH, hτ⟩ := firstContact_by (hcontinuity.sub continuous_const)
      ⟨H.coe_nonneg, le_rfl⟩ (sub_nonneg.mpr hhit.le)
    have hroot := firstContact_root (hcontinuity.sub continuous_const) (sub_neg.mpr hbelow) hτ
    exact ⟨hξ.1, hξ.2.1, hξ.2.2, hport, hactual, hcontinuity, hhit, τ, hroot.1, hτH, hτ,
      sub_eq_zero.mp hroot.2.1, fun t ht hb => sub_neg.mp (hroot.2.2.2 t ht hb)⟩

end
end MindFormal.A924MovingReturnRepair

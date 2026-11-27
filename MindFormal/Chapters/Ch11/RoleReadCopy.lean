import MindFormal.Chapters.Ch11.RoleReadCertificate
import MindFormal.Chapters.Ch11.RoleCopy
import MindFormal.Example.PageRoleRouting
set_option linter.style.header false

/-! The first native request, its perceived literal and the persistent strict-past latch. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (T h a : ℝ≥0)
    {K D : Type*} [Fintype K] [Fintype D]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ)
    (demo : D → ℝ) (right cue : Fin N) {U X Kw Q bx bw bq bWq bb Te d : ℝ}

local notation "E" => experimentWorld P B hB H W
local notation "Δ" => roleLinkError P U X Kw (jumpVariation cut targetJump T) bx bw T
local notation "Jq" => roleQueryChange P X Q h bWq
local notation "wR" => roleDemoLower P (Fintype.card D) U Te d
local notation "x₀" => roleBlankBound P X Kw bb ((T : ℝ)-a)

/-- PG1.9–12 including the copied literal. All entering bounds and the
native request are derived; the only additional hold is the interface's
presentation on I. I need not be measurable. A later act cannot change
which first request the original strict-past selector reads. -/
theorem role_read_copy_certificate
    (hc : ∀ k, 0 ≤ cut k) (hsat : P.saturated = false)
    (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw) (hKw : 0 ≤ Kw) (hQ : 0 ≤ Q)
    (hbq : 0 ≤ bq) (hbWq : 0 ≤ bWq) (hbb : 0 ≤ bb)
    (hX : 1 - P.activity.g + 2 * bx < X)
    (hu : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      0 ≤ stepSignal cut inputJump s i ∧ stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (htrain : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T →
      ∀ hist, ChronologicalHistory hist → ∀ i,
      0 ≤ strictPastInput W.world s hist ω i - stepSignal cut inputJump s i ∧
      strictPastInput W.world s hist ω i - stepSignal cut inputJump s i ≤ P.a)
    (hclose : roleDoseBound P U X T + Δ < Kw)
    (hTe : 0 ≤ Te) (hd : 0 ≤ d) (hdemo : ∀ k, 0 ≤ demo k)
    (hdemoT : ∀ k, demo k + d ≤ T)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (demo k) (demo k + d)) (Ioc (demo l) (demo l + d)))
    (hplateau : ∀ k, ∀ s ∈ Ioc (demo k) (demo k + d),
      stepSignal cut inputJump s right = U ∧ stepSignal cut targetJump s right = Te ∧
      stepSignal cut targetJump s cue = Te)
    (hright : P.outputs right = true)
    (hwrong : ∀ i, P.outputs i = true → i ≠ right → i ≠ cue ∧
      ∀ s ∈ Icc (0 : ℝ) T, stepSignal cut inputJump s i = 0)
    (ha : (a : ℝ) ≤ T - P.pause false)
    (hblank : ∀ᵐ ω ∂B.μ, ∀ s ∈ Ioc (a : ℝ) T, ∀ hist, ChronologicalHistory hist →
      ∀ i, strictPastInput W.world s hist ω i ≤ P.a)
    (hquery : ∀ᵐ ω ∂B.μ, ∀ s ∈ Ioc (T : ℝ) (T + h : ℝ≥0),
      ∀ hist, ChronologicalHistory hist →
      (∀ i, strictPastInput W.world s hist ω i ≤ P.activity.σ + P.a) ∧
      ((∀ n τ i, hist.val n = (τ, Sum.inl i) → (T : ℝ) ≤ τ → s ≤ τ) →
        ∀ i, |strictPastInput W.world s hist ω i - roleCueInput P cue i| ≤ P.a))
    (hblankSmall : N * Kw / P.activity.σ < 1)
    (hready : ∀ s ∈ Icc ((T : ℝ) - P.pause false) T,
      roleBlankBound P X Kw bb (s - a) + 2 * P.a < P.action)
    (hTo : 0 < roleCueTarget P X Q)
    (hhs : Real.log 2 / P.activity.ν < h) (hwR : Δ + Jq < wR)
    (hleftMargin : roleLeftScore P X (Δ + Jq) x₀ bq < P.action)
    (hrightMargin : P.action < roleRightScore P X Q wR (Δ + Jq) bq h)
    (c : ℝ≥0) (literal : Fin N) (I : Set Ω) {bc : ℝ} (hbc : 0 ≤ bc)
    (hAllH : T + (h + c) ≤ H)
    (hAllQ : Kw + roleQueryChange P X Q (h + c) bWq < Q)
    (hpost : ∀ᵐ ω ∂B.μ, ∀ s ∈ Ioc (T : ℝ) (T + (h + c) : ℝ≥0),
      ∀ hist, ChronologicalHistory hist →
      ∀ i, strictPastInput W.world s hist ω i ≤ P.activity.σ + P.a)
    (hcopy : ∀ ω ∈ I, ∀ hist, ChronologicalHistory hist →
      ∀ n τ, hist.val n = (τ, Sum.inl right) → τ ∈ Icc (T : ℝ) (T + h : ℝ≥0) →
      (∀ m s i, hist.val m = (s, Sum.inl i) → (T : ℝ) ≤ s → τ ≤ s) →
      ∀ s ∈ Ioc τ (τ + c), ∀ i,
        |strictPastInput W.world s hist ω i - roleCueInput P literal i| ≤ P.a)
    (hcopyMargin : P.awareness <
      roleCueTarget P X Q * (1 - Real.exp (-P.activity.ν * c)) - 4 * bc) :
    ∀ᵐ ω ∂B.μ, ω ∈ I →
      (∀ s ∈ Icc (0 : ℝ) (T+(h+c) : ℝ≥0), ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw) →
      (∀ s ∈ Icc (T : ℝ) (T+h : ℝ≥0), ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i)) -
          ((E).supportHistory ω).driver T (.inr (.inl i))| ≤ bq) →
      (∀ s ∈ Icc (T : ℝ) (T+(h+c) : ℝ≥0), ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i,j)) -
          ((E).supportHistory ω).driver T (.inl (i,j))| ≤ bWq) →
      (∀ s ∈ Icc (a : ℝ) T, ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i)) -
          ((E).supportHistory ω).driver a (.inr (.inl i))| ≤ bb) →
      (∀ τ ∈ Icc (T : ℝ) (T+h : ℝ≥0), ∀ s ∈ Icc τ (τ+c), ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i, j)) -
          ((E).supportHistory ω).driver τ.toNNReal (.inl (i, j))| ≤ bWq) →
      (∀ τ ∈ Icc (T : ℝ) (T+h : ℝ≥0), ∀ s ∈ Icc τ (τ+c), ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i)) -
          ((E).supportHistory ω).driver τ.toNNReal (.inr (.inl i))| ≤ bc) →
      ∃ n τ, τ ∈ Icc (T : ℝ) (T+h : ℝ≥0) ∧
        (E).supportRecord H false n ω = (τ,Sum.inl right) ∧
        (∀ m s i, (E).supportRecord H false m ω = (s,Sum.inl i) → (T : ℝ) ≤ s → τ ≤ s) ∧
        literal ∈ (E).aware ω (τ+c) P.awareness ∧
        (∀ s > τ, firstQueryRole T (actionPast s
          ((((E).supportHistory ω).toFinite H).coupledHistory false).val) = some right) ∧
        ∀ i j, |mindRelation (((E).supportHistory ω).state (τ+c)) i j -
          mindRelation (((E).supportHistory ω).state τ) i j| ≤ roleQueryChange P X Q c bWq := by
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hQclose : Kw+Jq < Q := by
    apply lt_of_le_of_lt _ hAllQ
    apply add_le_add le_rfl
    unfold roleQueryChange
    exact add_le_add (mul_le_mul_of_nonneg_left
      (by exact_mod_cast le_add_of_nonneg_right c.coe_nonneg)
      (roleQueryRate_nonneg P hX0 hQ)) le_rfl
  have hsub : T+h ≤ T+(h+c) := add_le_add le_rfl (le_add_of_nonneg_right (zero_le : 0 ≤ c))
  have hH : T+h ≤ H := hsub.trans hAllH
  have hTq : T ≤ T+h := le_add_of_nonneg_right (zero_le : 0 ≤ h)
  have hread := role_native_read_certificate P B hB H W T h a
    cut inputJump targetJump demo right cue
    hc hsat hU hbx hbw hKw hQ hbq hbWq hbb hX hu hmodel htrain hclose hTe hd hdemo hdemoT
    hdis hplateau hright hwrong ha hH hblank hquery hblankSmall hready hQclose hTo hhs
    hwR hleftMargin hrightMargin
  filter_upwards [hread, role_prefix_certificate P B hB H W T cut inputJump targetJump hc hsat
    hU hbx hKw hX hu hmodel htrain hclose,
    physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData,hpost]
      with ω hread hp hgood hmax hI hx hw hxq hwq hxb hwc hxc
  let G := (E).supportHistory ω
  let hist := ((G.toFinite H).coupledHistory false).val
  have hxq0 : ∀ s ∈ Icc (0 : ℝ) (T+h : ℝ≥0), ∀ i,
      |G.driver s.toNNReal (.inr (.inl i))| ≤ bx :=
    fun s hs ↦ hx s ⟨hs.1,hs.2.trans (by exact_mod_cast hsub)⟩
  have hwq0 : ∀ s ∈ Icc (T : ℝ) (T+h : ℝ≥0), ∀ i j,
      |G.driver s.toNNReal (.inl (i,j))-G.driver T (.inl (i,j))| ≤ bWq :=
    fun s hs ↦ hwq s ⟨hs.1,hs.2.trans (by exact_mod_cast hsub)⟩
  obtain ⟨n,τ,hτ,hn,hfirst⟩ := hread hxq0 hw hxq hwq0 hxb
  have hp' := hp (fun s hs ↦ hxq0 s ⟨hs.1,hs.2.trans (by exact_mod_cast hTq)⟩) hw
  have hi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) H) :
      G.input s = strictPastInput W.world s hist ω :=
    input_from_native_history P B hB H W ω hgood H s hs
  have hcap := role_query_cap P B hB H W ω T (h+c) hsat hQ hbx hbWq hX.le hx hwq (by
    intro s hs i
    rw [hi ⟨T.coe_nonneg.trans hs.1.le,hs.2.trans (by exact_mod_cast hAllH)⟩]
    exact hmax s hs hist ((G.toFinite H).coupledHistory false).property i)
    (fun i j ↦ (hp' T ⟨T.coe_nonneg,le_rfl⟩).1 i j |>.le) hAllQ
  have hτc : τ+c ≤ (T+(h+c) : ℝ≥0) := by
    have hh : τ ≤ (T : ℝ)+h := hτ.2
    simp only [NNReal.coe_add]
    linarith
  have hcopyInput := hcopy ω hI hist ((G.toFinite H).coupledHistory false).property n τ hn hτ hfirst
  have he := role_presented_activity_lower P B hB H W ω literal
    (T.coe_nonneg.trans hτ.1) (le_add_of_nonneg_right c.coe_nonneg) hbx hbc hX.le hTo.le
    (fun s hs ↦ hx s ⟨hs.1,hs.2.trans hτc⟩) (hxc τ hτ)
    (fun s hs i j ↦ (hcap s ⟨hτ.1.trans hs.1.le,hs.2.trans hτc⟩ i j).1.le) (by
      intro s hs i
      rw [hi ⟨T.coe_nonneg.trans (hτ.1.trans hs.1.le),
        (hs.2.trans hτc).trans (by exact_mod_cast hAllH)⟩]
      exact hcopyInput s hs i)
  have haware : literal ∈ (E).aware ω (τ+c) P.awareness := by
    change P.awareness ≤ mindActivity (G.state (τ+c)) literal
    have he' : roleCueTarget P X Q*(1-Real.exp (-P.activity.ν*c))-4*bc ≤
        mindActivity (G.state (τ+c)) literal := by simpa only [add_sub_cancel_left] using he
    exact hcopyMargin.le.trans he'
  refine ⟨n,τ,hτ,hn,hfirst,haware,?_,?_⟩
  · intro s hs
    exact firstQueryRole_latched T hist ((G.toFinite H).coupledHistory false).property
      hn hτ.1 hs hfirst
  · have hh := role_query_window_change P B hB H W ω hsat
      (T.coe_nonneg.trans hτ.1) (le_add_of_nonneg_right c.coe_nonneg) hbx hX.le
      (fun s hs ↦ hx s ⟨hs.1, hs.2.trans hτc⟩)
      (fun s hs i j ↦ (hcap s ⟨hτ.1.trans hs.1.le, hs.2.trans hτc⟩ i j).1.le)
      (by
        intro s hs i
        rw [hi ⟨T.coe_nonneg.trans (hτ.1.trans hs.1.le),
          (hs.2.trans hτc).trans (by exact_mod_cast hAllH)⟩]
        exact hmax s ⟨hτ.1.trans_lt hs.1, hs.2.trans hτc⟩
          hist ((G.toFinite H).coupledHistory false).property i)
      (hwc τ hτ (τ+c) ⟨le_add_of_nonneg_right c.coe_nonneg, le_rfl⟩)
    simpa only [add_sub_cancel_left] using hh

end
end MindFormal.Page

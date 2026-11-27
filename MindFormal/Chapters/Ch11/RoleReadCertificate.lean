import MindFormal.Chapters.Ch11.RoleLearned
import MindFormal.Chapters.Ch11.RoleReadPrefix
import MindFormal.Chapters.Ch11.RoleClock
import MindFormal.Run.SupportRecords
set_option linter.style.header false

/-! The learned-role native read, with every entering bound discharged. -/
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

/-- PG1.9–12: any finite display meeting the printed scalar inequalities,
in any causal world with the entry's presentation/return holds, produces its
first post-acquisition native act at the taught role by the query deadline.
The cap, all learned rows, entering activity and clock readiness are conclusions
of the same zero-start experiment. Other eligible roles must be unshown in the
primitive display; no restriction is placed on their count or their values. -/
theorem role_native_read_certificate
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
    (ha : (a : ℝ) ≤ T - P.pause false) (hH : T + h ≤ H)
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
    (hQclose : Kw + Jq < Q) (hTo : 0 < roleCueTarget P X Q)
    (hhs : Real.log 2 / P.activity.ν < h) (hwR : Δ + Jq < wR)
    (hleftMargin : roleLeftScore P X (Δ + Jq) x₀ bq < P.action)
    (hrightMargin : P.action < roleRightScore P X Q wR (Δ + Jq) bq h) :
    ∀ᵐ ω ∂B.μ,
      (∀ s ∈ Icc (0 : ℝ) (T+h : ℝ≥0), ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw) →
      (∀ s ∈ Icc (T : ℝ) (T+h : ℝ≥0), ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i)) -
          ((E).supportHistory ω).driver T (.inr (.inl i))| ≤ bq) →
      (∀ s ∈ Icc (T : ℝ) (T+h : ℝ≥0), ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i,j)) -
          ((E).supportHistory ω).driver T (.inl (i,j))| ≤ bWq) →
      (∀ s ∈ Icc (a : ℝ) T, ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i)) -
          ((E).supportHistory ω).driver a (.inr (.inl i))| ≤ bb) →
      ∃ n τ, τ ∈ Icc (T : ℝ) (T+h : ℝ≥0) ∧
        (E).supportRecord H false n ω = (τ,Sum.inl right) ∧
        ∀ m s i, (E).supportRecord H false m ω = (s,Sum.inl i) → (T : ℝ) ≤ s → τ ≤ s := by
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hΔ : 0 ≤ Δ := (role_budgets_nonneg P hU hX0 hKw
    ((jumpVariation_mono cut targetJump).1 T) hbx hbw T.coe_nonneg).2.2.1
  have hJ : 0 ≤ Jq := by
    unfold roleQueryChange
    exact add_nonneg (mul_nonneg (roleQueryRate_nonneg P hX0 hQ) h.coe_nonneg) hbWq
  have haT : a ≤ T := by
    change (a : ℝ) ≤ T
    linarith [P.pause_pos false]
  have hTTh : T ≤ T+h := le_add_of_nonneg_right (zero_le : 0 ≤ h)
  have hTH : T ≤ H := hTTh.trans hH
  filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData,
    role_prefix_certificate P B hB H W T cut inputJump targetJump hc hsat hU hbx hKw hX
      hu hmodel htrain hclose,
    role_learned_rows P B hB H W T cut inputJump targetJump hc hsat hU hbx hKw hX
      hu hmodel htrain hclose hTe hd demo hdemo hdemoT hdis right cue hplateau,
    hblank,hquery] with ω hgood hp hl hb hq hx hw hxq hwq hxb
  let G := (E).supportHistory ω
  let hist := ((G.toFinite H).coupledHistory false).val
  have hi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) H) :
      G.input s = strictPastInput W.world s hist ω :=
    input_from_native_history P B hB H W ω hgood H s hs
  have hxT : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      |G.driver s.toNNReal (.inr (.inl i))| ≤ bx :=
    fun s hs ↦ hx s ⟨hs.1,hs.2.trans (by exact_mod_cast hTTh)⟩
  have hp' := hp hxT hw
  have hl' := hl hxT hw
  have hblankInput : ∀ s ∈ Ioc (a : ℝ) T, ∀ i, G.input s i ≤ P.a := by
    intro s hs i
    rw [hi ⟨a.coe_nonneg.trans hs.1.le,hs.2.trans (by exact_mod_cast hTH)⟩]
    exact hb s hs hist ((G.toFinite H).coupledHistory false).property i
  have hblankBound : ∀ s ∈ Icc (a : ℝ) T, ∀ i,
      mindActivity (G.state s) i ≤ roleBlankBound P X Kw bb (s-a) := by
    intro s hs
    apply role_blank_bound P B hB H W ω a.coe_nonneg hs.1 hKw hbx hbb hX.le hblankSmall
    · exact fun r hr ↦ hxT r ⟨hr.1,hr.2.trans hs.2⟩
    · intro r hr i
      simpa only [Real.toNNReal_coe] using hxb r ⟨hr.1,hr.2.trans hs.2⟩ i
    · exact fun r hr i j ↦ (hp' r ⟨a.coe_nonneg.trans hr.1.le,hr.2.trans hs.2⟩).1 i j |>.le
    · exact fun r hr ↦ hblankInput r ⟨hr.1,hr.2.trans hs.2⟩
  have hmax : ∀ s ∈ Ioc (T : ℝ) (T+h : ℝ≥0), ∀ i, G.input s i ≤ P.activity.σ+P.a := by
    intro s hs i
    rw [hi ⟨T.coe_nonneg.trans hs.1.le,hs.2.trans (by exact_mod_cast hH)⟩]
    exact (hq s hs hist ((G.toFinite H).coupledHistory false).property).1 i
  have hqc := role_query_cap P B hB H W ω T h hsat hQ hbx hbWq hX.le hx hwq hmax
    (fun i j ↦ (hp' T ⟨T.coe_nonneg,le_rfl⟩).1 i j |>.le) hQclose
  have hcap : ∀ s ∈ Icc (T : ℝ) ((T : ℝ)+h), ∀ i j, |mindRelation (G.state s) i j| ≤ Q :=
    fun s hs i j ↦ (hqc s hs i j).1.le
  have hchange : ∀ s ∈ Icc (T : ℝ) ((T : ℝ)+h), ∀ i j,
      |mindRelation (G.state s) i j-mindRelation (G.state T) i j| ≤ Jq := by
    intro s hs i j
    apply (hqc s hs i j).2.trans
    unfold roleQueryChange
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [hs.2] : s-T ≤ h)
      (roleQueryRate_nonneg P hX0 hQ)) le_rfl
  have hclockBlank : ∀ s ∈ Icc ((T : ℝ)-G.pause false) T, ∀ i,
      G.reads.guards false (G.realPath s) i < 0 := by
    intro s hs i
    change (if P.outputs i then
      G.reads.output (physicalReadState i (G.realPath s))-P.action else -1) < 0
    split_ifs
    · have hh := hblankBound s ⟨ha.trans hs.1,hs.2⟩ i
      have he := (abs_lt.mp (score_error P.a_pos (physicalReadState i (G.realPath s)).val)).2
      change G.reads.output (physicalReadState i (G.realPath s))-mindActivity (G.state s) i <
        2*P.a at he
      linarith [hready s hs]
    · norm_num
  obtain ⟨n,τ,hτ,hn,hfirst⟩ := native_first_after_blank (G.native H false) T.coe_nonneg
    (le_add_of_nonneg_right h.coe_nonneg) (by exact_mod_cast hH) hclockBlank right (by
      intro t ht hbefore
      have hcue : ∀ s ∈ Ioc (T : ℝ) t, ∀ i, |G.input s i-roleCueInput P cue i| ≤ P.a := by
        intro s hs i
        have hsH : s ∈ Icc (0 : ℝ) H :=
          ⟨T.coe_nonneg.trans hs.1.le,(hs.2.trans ht.2).trans (by exact_mod_cast hH)⟩
        rw [hi hsH]
        apply (hq s ⟨hs.1,hs.2.trans ht.2⟩ hist
          ((G.toFinite H).coupledHistory false).property).2 _ i
        intro m r j hm hTr
        have hm' : (E).supportRecord H false m ω = (r,Sum.inl j) := hm
        exact hs.2.trans (hbefore m r j
          (((E).support_record_event_iff H false m ω r j).mp hm') hTr)
      have hnq : ∀ s ∈ Icc (T : ℝ) ((T : ℝ)+h), ∀ i,
          |G.driver s.toNNReal (.inr (.inl i))-G.driver (T : ℝ).toNNReal (.inr (.inl i))| ≤ bq :=
        by
          intro s hs i
          simpa only [Real.toNNReal_coe] using hxq s hs i
      constructor
      · intro i hir
        change (if P.outputs i then
          G.reads.output (physicalReadState i (G.realPath t))-P.action else -1) < 0
        split_ifs with hout
        · have hw' := hwrong i hout hir
          have he := (role_query_read_prefix P B hB H W ω right i cue hw'.1 T.coe_nonneg ht
            hbx hbq hΔ hJ hX.le hTo hhs.le hwR.le hx hnq hcap hchange hl'.1 (hl'.2.1 right)
            (hl'.2.2 i hw'.2) (hblankBound T ⟨by exact_mod_cast haT,le_rfl⟩ i) hcue).1
          linarith
        · norm_num
      · intro he
        subst t
        have hr := role_query_right_deadline P B hB H W ω right cue T.coe_nonneg
          hbx hbq hΔ hJ hX.le hTo hhs.le hwR.le hx hnq hcap hchange hl'.1 (hl'.2.1 right) hcue
        change 0 ≤ (if P.outputs right then
          G.reads.output (physicalReadState right (G.realPath ((T : ℝ)+h)))-P.action else -1)
        rw [ite_eq_left hright]
        linarith)
  refine ⟨n,τ,hτ,((E).support_record_event_iff H false n ω τ right).mpr hn,?_⟩
  intro m s i he hs
  exact hfirst m s i (((E).support_record_event_iff H false m ω s i).mp he) hs

end
end MindFormal.Page

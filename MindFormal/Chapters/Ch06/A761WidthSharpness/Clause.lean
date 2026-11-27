import MindFormal.Chapters.Ch06.A761WidthSharpness.Widths
import MindFormal.Chapters.Ch06.A761WidthSharpness.Prepare
import MindFormal.Chapters.Ch06.A761WidthSharpness.BranchLimit
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! # G11 — native width sharpness (ORDER L761)

**Takes.** Any filtered probability space carrying finitely many independent standard Brownian
sources, one per coordinate of the three-content member (`BrownianFiltration μ ℱ B` with
`B : Coord → ℝ≥0 → Ω → ℝ`), with every null set in the time-zero information and a
right-continuous filtration. Nothing else: no reference, enclosure, winner, record or law is a
premise.

**Provides.** (1) (SE21)'s member as an admitted instance of EQUATIONS for every gain/learning
rate `m > 0` and noises `χ, ς > 0` (`mind`, `mind_admission`), and its complete native run on the
ground from any entering condition — state, attention release, residual `j`-pulse
(`experiment`, `Entry`); on almost every draw the run's pathwise native equations with each
innovation its level times its own source (`Draw`, `draw_ae`). (2) The controlled-path transfer
(`Run/A761WidthSharpness/Tube.lean`, `controlled_transfer`): a run whose innovation stays in a tube
around a continuous control follows the controlled path, with its own native mode, by the drift's
Lipschitz constant on the box; with the translated Brownian tube (`joint_brownian_translatedTube`)
this gives positive-probability events (`skel_follow`, `prep_follow`). (3) The widths
(`width_zero`, `width_high`, `enclosure_universal`): from section 6's state the sought target at
every `t > 0` is `0` and above `9/10 - η` on positive-probability events with no hit before `t`, so
almost-sure deterministic enclosures are `[0, 1 - g]`. (4) The compatible earlier history of
section 7's condition (`prep_follow`): the tied race at zero won by `j`, the state at `2 - d`
within any `δ` of section 7's. (5) (SE23) (`branch_limit`): the release race at `d` read from the
two cue value sources (`up_wins`, `down_wins`), the sought target on each branch (`branch_target_j`
within `w̄(20 + 9X)` of `79/210`, `branch_target_l` zero after `d`), the same-innovation
comparisons (`sought_above`, `sought_below`, `sought_near_zero`), independence of the sought source
from the race (`comp_race_indep`), the race's symmetric law (`source_race`, `raceF_zero`,
`raceF_near_zero`), passage continuity in the held target (`sourcePassage_continuous`) and in the
level (`zero_level_cont`), and the limits of `P(W_j)`, `P(W_ℓ)`, both conditional hit chances and
the unconditional one.

**Proved scope.** Every `m, χ, ς > 0` for (0)–(2) and (4); every `t > 0` and `η > 0` for (3);
for (5) every fixed `χ > 0`, deadline `0 < t ≤ 1` and `η > 0`, with the family `m = d³`, `ς = d`,
pulse `d`, and an explicit `d₀`. All writers (II both terms, III, D4), the full pool, both native
clocks with releases and ties, activity reflected at zero only, links and values unbounded.

**How a consumer instantiates it.** Pass the ground (`hB`, `hnull`) and the member's constants;
read events through `experiment … e` with `infoEntry`, `prepEntry` or `branchEntry d`; use `Draw`
for pathwise statements on almost every draw; use `controlled_transfer` with any continuous
controlled path whose traces follow D4 and whose mode the run reads. -/

namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}

/-- Every almost-sure deterministic enclosure of the sought target before the hit, from
section 6's state, is the universal one `[0, 1 - g]` at every positive time. -/
theorem enclosure_universal (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {m χ ς : ℝ} (hm : 0 < m)
    (hχ : 0 < χ) (hς : 0 < ς) (lo hi : ℝ≥0 → ℝ)
    (henc : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, (∀ r : ℝ≥0, r < s → GivenCompleteHistory.activity
        (experiment hB hnull hm hχ hς infoEntry).observed () r ω 2 < 1 / 5) →
      lo s ≤ GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed
          () s ω 2 ∧
        GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed
          () s ω 2 ≤ hi s)
    {t : ℝ≥0} (ht : 0 < t) : lo t ≤ 0 ∧ 1 - 1 / 10 ≤ hi t := by
  have hex : ∀ {A : Set Ω}, 0 < μ A → ∃ ω ∈ A, ∀ s : ℝ≥0, (∀ r : ℝ≥0, r < s →
      GivenCompleteHistory.activity (experiment hB hnull hm hχ hς infoEntry).observed
        () r ω 2 < 1 / 5) →
      lo s ≤ GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed
          () s ω 2 ∧
        GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed
          () s ω 2 ≤ hi s := by
    intro A hA
    by_contra hn
    push Not at hn
    have hsub : A ⊆ {ω | ¬ ∀ s : ℝ≥0, (∀ r : ℝ≥0, r < s → GivenCompleteHistory.activity
        (experiment hB hnull hm hχ hς infoEntry).observed () r ω 2 < 1 / 5) →
      lo s ≤ GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed
          () s ω 2 ∧
        GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed
          () s ω 2 ≤ hi s} := by
      intro ω hω
      obtain ⟨s, hs1, hs2⟩ := hn ω hω
      intro h
      exact absurd (h s hs1).2 (not_le.mpr (hs2 (h s hs1).1))
    have := measure_mono_null hsub (ae_iff.mp henc)
    exact absurd this hA.ne'
  refine ⟨?_, ?_⟩
  · obtain ⟨ω, ⟨hno, hz⟩, he⟩ := hex (width_zero hB hnull hm hχ hς ht)
    have := (he t fun r hr ↦ hno r hr.le).1
    rwa [hz] at this
  · by_contra hlt
    push Not at hlt
    have hη : 0 < 1 - 1 / 10 - hi t := by linarith
    obtain ⟨ω, ⟨hno, hhi⟩, he⟩ := hex (width_high hB hnull hm hχ hς ht hη)
    have := (he t fun r hr ↦ hno r hr.le).2
    linarith

/-- 11.11.5, (SE21)–(SE23): the target bounds can be as wide as zero and one minus the activity
offset, even immediately after the current time, and narrower finite-time predictions then need
the probability enclosure or information about the native branches; on EQUATIONS' mind.

**Mind and ground.** `mind m χ ς` is (SE21)'s member: contents `j = 0`, `ℓ = 1`, sought `i = 2`
(tie order `j, ℓ, i`), `ν = σ = 1`, `g = 1/10`, `β = 1/2`, awareness bar `α = 1/5`, `ψ = [·]₊`,
`𝓡 = 0`, `c(r) = r`, gain `M = m`, learning `η = (m, m)`, identity response, delivery
`κ(u_B) = (u_i, 0)`, primary `{i}`, drive `D(u,q,v) = u + q(1/10 + 20|v₁(1)|/(1+|v₁(1)|))`,
attention read `Y = v₂(1)`, threshold `-1`, refractory `2`, action read `O = x`, threshold ten,
action refractory one; each activity, relation and value coordinate is a constant loading of its
own original source (`χ` on the sought activity, `ς` elsewhere), traces none. The world holds
input one on `i` and zero on both cues, whatever the actions. The ground is any filtered
probability space with finitely many independent standard Brownian sources indexed by the
coordinates (`hB`), every null set in the time-zero information (`hnull`), a right-continuous
filtration. `experiment … e` is the member's complete native run from the entering condition `e`
(state, attention release, residual `j`-pulse), with every writer, value, trace, the pool and
both native clocks moving and activity alone reflected at zero.

**Conclusions.**
(0) For all `m, χ, ς > 0` the member is admitted (EQUATIONS' C1–C3 and declared signs).
(1) *Widths.* From section 6's informative state (`infoEntry`: activities `(1, 1, 1/10)`, values
`v_j = (0,1)`, `v_ℓ = (1,0)`, `v_i = (0,0)`, relations and traces zero, clocks released, no
pulse), for all `m, χ, ς > 0` and every deadline `t > 0`: with positive probability the sought
activity stays below `1/5` through `t` and its complete target at `t` is `0`; for every `η > 0`,
with positive probability it stays below `1/5` through `t` and its target at `t` exceeds
`1 - g - η = 9/10 - η`. Hence every deterministic `lo, hi` enclosing the target almost surely at
all times before the first hit satisfy `lo t ≤ 0` and `1 - g ≤ hi t` at every `t > 0`: the exact
target infimum and supremum over histories not yet hitting are `0` and `1 - g` (the target is
always in `[0, 1 - g)`), from the same current state and immediately after it.
(2) *The compatible earlier history* of section 7's condition. From section 7's state
(`branchStart`: activities `(1, 1, 1/10)`, each trace equal to its activity, first value
components `(0, 1, 0)` on `(j, ℓ, i)`, second components zero, relations zero), clocks released
and no pulse, for all `m, χ, ς > 0`, `0 < d < 2` and `δ > 0`: with positive probability the state
at `2 - d` is within `δ` of section 7's state, the first focus event is `j`'s, at zero (the tied
race, by the instance's order), and there is no other focus event through `2 - d`; so restarting
at `2 - d` leaves `j`'s pulse residual `d` and the attention release `d` later.
(3) *(SE23).* The family at `d > 0`: gain and learning `m = d³`, noise `d` on every innovation
except the sought activity's, fixed `χ > 0` on it, entering at section 7's state with `j`'s
residual pulse `d` and the attention release at `d` (`branchEntry d`). For every deadline
`0 < t ≤ 1` and `η > 0` there is `d₀ > 0` such that for all `0 < d < d₀`: each cue wins the
release at `d` (`winEvent … w`: the first attention record is `(d, w)`) with probability within
`η` of `1/2`; conditional on `j` winning, the probability that the sought activity reaches `1/5`
by `t` (`hitEvent`) is within `η` of `𝔉_t[79/210]`; conditional on `ℓ` winning, within `η` of
`𝔉_t[0]`; and unconditionally within `η` of `(𝔉_t[79/210] + 𝔉_t[0])/2`. Here `𝔉_t[T]`
(`passageF`) is 11.11's constant-target passage probability: the reflected comparison with rate
one, norm `χ`, held target `T`, start `1/10`, driven by the sought content's own original source,
reaching `1/5` by `t` (G10's `sourcePassage` on that source's ground); `79/210` is the sought
target with `j` attended at zero relations and entering values, and on `ℓ`'s branch the target
is exactly zero after `d`. The two native branches of one starting mind thus approach the two
ends of the scalar envelope for the target range `[0, 79/210]`; the envelope is sharp given only
the target-range information, while the branch probabilities, if known, tighten it to their
mixture.

**Hypotheses.** None beyond the ground's. **Supplied steps:** none. -/
@[clause "11.11" 5]
theorem result_11_11_5_L761 (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    (∀ m χ ς : ℝ, 0 < m → 0 < χ → 0 < ς → InstanceAdmission (mind m χ ς)) ∧
    (∀ {m χ ς : ℝ} (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (t : ℝ≥0), 0 < t →
      0 < μ {ω | (∀ s : ℝ≥0, s ≤ t → GivenCompleteHistory.activity
          (experiment hB hnull hm hχ hς infoEntry).observed () s ω 2 < 1 / 5) ∧
        GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed
          () t ω 2 = 0} ∧
      (∀ η : ℝ, 0 < η → 0 < μ {ω | (∀ s : ℝ≥0, s ≤ t → GivenCompleteHistory.activity
          (experiment hB hnull hm hχ hς infoEntry).observed () s ω 2 < 1 / 5) ∧
        1 - 1 / 10 - η < GivenCompleteHistory.target
          (experiment hB hnull hm hχ hς infoEntry).observed () t ω 2}) ∧
      ∀ lo hi : ℝ≥0 → ℝ, (∀ᵐ ω ∂μ, ∀ s : ℝ≥0, (∀ r : ℝ≥0, r < s →
          GivenCompleteHistory.activity (experiment hB hnull hm hχ hς infoEntry).observed
            () r ω 2 < 1 / 5) →
        lo s ≤ GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed
            () s ω 2 ∧
          GivenCompleteHistory.target (experiment hB hnull hm hχ hς infoEntry).observed
            () s ω 2 ≤ hi s) →
        lo t ≤ 0 ∧ 1 - 1 / 10 ≤ hi t) ∧
    (∀ {m χ ς : ℝ} (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) {d : ℝ≥0}, 0 < d → (d : ℝ) < 2 →
      ∀ δ : ℝ, 0 < δ → 0 < μ {ω |
        ‖(experiment hB hnull hm hχ hς prepEntry).observed.path () (2 - d) ω - branchState‖ < δ ∧
        ((experiment hB hnull hm hχ hς prepEntry).observed.records (2 - d) ω () true).val.val 0 =
          ((0 : ℝ), Sum.inl 0) ∧
        ((experiment hB hnull hm hχ hς prepEntry).observed.records (2 - d) ω () true).val.val 1 =
          emptyActionSlot (Fin 3)}) ∧
    (∀ {χ : ℝ} (hχ : 0 < χ) {t : ℝ≥0}, 0 < t → t ≤ 1 → ∀ η : ℝ, 0 < η →
      ∃ d₀ : ℝ≥0, 0 < d₀ ∧ ∀ d : ℝ≥0, ∀ hd : 0 < d, d < d₀ →
        |μ.real (winEvent hB hnull hχ d hd 0) - 1 / 2| < η ∧
        |μ.real (winEvent hB hnull hχ d hd 1) - 1 / 2| < η ∧
        |μ.real (hitEvent hB hnull hχ d hd t ∩ winEvent hB hnull hχ d hd 0) /
            μ.real (winEvent hB hnull hχ d hd 0) - passageF hB χ t (79 / 210)| < η ∧
        |μ.real (hitEvent hB hnull hχ d hd t ∩ winEvent hB hnull hχ d hd 1) /
            μ.real (winEvent hB hnull hχ d hd 1) - passageF hB χ t 0| < η ∧
        |μ.real (hitEvent hB hnull hχ d hd t) -
            (passageF hB χ t (79 / 210) + passageF hB χ t 0) / 2| < η) := by
  refine ⟨fun m χ ς hm hχ hς ↦ mind_admission hm hχ hς, fun hm hχ hς t ht ↦
    ⟨width_zero hB hnull hm hχ hς ht, fun η hη ↦ ?_, fun lo hi henc ↦
      enclosure_universal hB hnull hm hχ hς lo hi henc ht⟩,
    fun hm hχ hς d hd hd2 δ hδ ↦ ?_, fun hχ t ht0 ht1 η hη ↦
      branch_limit hB hnull hχ ht0 ht1 hη⟩
  · have := width_high hB hnull hm hχ hς ht hη
    simpa only [show (1 : ℝ) - 1 / 10 - η = 9 / 10 - η by norm_num] using this
  · set δ' := min δ (1 / 40)
    have hδ' : 0 < δ' := lt_min hδ (by norm_num)
    refine (prep_follow hB hnull hm hχ hς hd hd2 hδ' (lt_of_le_of_lt (min_le_right _ _)
      (by norm_num))).trans_le (measure_mono fun ω ⟨h1, h2, h3⟩ ↦
        ⟨lt_of_lt_of_le h1 (min_le_left _ _), h2, h3⟩)

end
end MindFormal.A761WidthSharpness

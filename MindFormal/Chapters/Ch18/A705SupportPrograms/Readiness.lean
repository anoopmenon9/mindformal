import MindFormal.Chapters.Ch20.PreparationCost
import MindFormal.Run.ReadinessEvents
import MindFormal.Example.A641Practice.PreparationFinite
import MindFormal.Example.A641Practice.PreparationInputs
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 24.5's empty instrument and 24.10's cost, performance and checking-routine clauses. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A finite stopping-time value that is not reached by any deadline is infinite. -/
private theorem eq_top_of_not_le {τ : WithTop ℝ≥0} (h : ∀ H : ℝ≥0, ¬ τ ≤ H) : τ = ⊤ := by
  by_contra hne
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  exact h t ht.symm.le

/-- 24.5, clause 16 (RD1.1), on every admitted own-noise mind: an empty calibrated
instrument has no notice event. Hypotheses: none beyond the experiment `E` (an original
admitted own-noise `StateExperiment`, all writers, gain, values, focus, acts and causal
returns native) and the declared bar `bar` and clearance `clearance` of any sign, so the
weak test `clearance = 0` is included. Conclusions: for every activity path `x` of the
contents (in particular the actual path of `E` or of any member of a complete experiment),
every time `t` and bar, the cue maximum `max_{i ∈ K_cue}(x_i(t) - bar)` over the empty cue list
is minus infinity, and no cue read occurs in any window `[onset, deadline]`; for `E`, the
first-notice time is infinite on every sample point and the notice event is empty at every
finite deadline. Supplied steps: none. -/
@[clause "24.5" 16]
theorem result_24_5_16_L706 :
    (∀ (x : ℝ → Fin N → ℝ) (bar clearance onset deadline t : ℝ),
      ((∅ : Readiness.Instrument N).image Prod.fst).sup
          (fun i ↦ ((x t i - bar : ℝ) : WithBot ℝ)) = ⊥ ∧
        ¬ Readiness.noticeRead x ∅ bar clearance onset deadline) ∧
    ∀ (E : StateExperiment Ω N n T Λ J) (bar clearance : ℝ),
      (∀ ω, Readiness.noticeTime E ∅ bar clearance ω = ⊤) ∧
        ∀ H : ℝ≥0, Readiness.noticed E ∅ bar clearance H = ∅ := by
  refine ⟨fun x bar clearance onset deadline t ↦ ⟨by simp, ?_⟩, fun E bar clearance ↦ ?_⟩
  · simp [Readiness.noticeRead]
  have hempty (H : ℝ≥0) : Readiness.noticed E ∅ bar clearance H = ∅ := by
    ext ω
    simp [Readiness.noticed, Readiness.noticeRead]
  refine ⟨fun ω ↦ eq_top_of_not_le fun H h ↦ ?_, hempty⟩
  have hm := (Readiness.notice_time_le_iff E ∅ bar clearance H ω).mp h
  rw [hempty H] at hm
  exact hm

/-- 24.5, clause 17 (RD1.1, with RD6.1's post-onset form), on every admitted own-noise
mind: an empty calibrated instrument has no understanding event. Hypotheses: none beyond the
experiment `E` (an original admitted own-noise `StateExperiment`, every mechanism native), the
bar and the clearance of any sign (the weak test `clearance = 0` included). Conclusions: for
every activity path no concurrent cue/implication read occurs in any window; for `E`, the first
concurrent-read time is infinite from onset zero and from every onset `τ`, and the
understanding event is empty at every finite deadline, from onset zero and from every onset.
Supplied steps: none. -/
@[clause "24.5" 17]
theorem result_24_5_17_L706 :
    (∀ (x : ℝ → Fin N → ℝ) (bar clearance onset deadline : ℝ),
      ¬ Readiness.understandingRead x ∅ bar clearance onset deadline) ∧
    ∀ (E : StateExperiment Ω N n T Λ J) (bar clearance : ℝ),
      (∀ ω, Readiness.understandingTime E ∅ bar clearance ω = ⊤) ∧
      (∀ (τ : Ω → ℝ≥0) ω, Readiness.understandingTimeFrom E ∅ bar clearance τ ω = ⊤) ∧
      (∀ H : ℝ≥0, Readiness.understood E ∅ bar clearance H = ∅) ∧
        ∀ (τ : Ω → ℝ≥0) (H : ℝ≥0), Readiness.understoodFrom E ∅ bar clearance τ H = ∅ := by
  refine ⟨fun x bar clearance onset deadline ↦ by simp [Readiness.understandingRead],
    fun E bar clearance ↦ ?_⟩
  have hempty (τ : Ω → ℝ≥0) (H : ℝ≥0) : Readiness.understoodFrom E ∅ bar clearance τ H = ∅ := by
    ext ω
    simp [Readiness.understoodFrom, Readiness.understandingRead]
  have htop (τ : Ω → ℝ≥0) (ω : Ω) : Readiness.understandingTimeFrom E ∅ bar clearance τ ω = ⊤ := by
    refine eq_top_of_not_le fun H h ↦ ?_
    have hm := (Readiness.understandingFrom_time_le_iff E ∅ bar clearance τ H ω).mp h
    rw [hempty τ H] at hm
    exact hm
  exact ⟨fun ω ↦ htop _ ω, htop, fun H ↦ hempty _ H, hempty⟩

/-- RD6.1: the strict pre-onset count of an output is at most the refractory cap of a
bounded onset. Derived from native spacing on the original record. -/
theorem preparatory_count_le (E : StateExperiment Ω N n T Λ J) (τ : Ω → ℝ≥0) (L : ℝ≥0)
    (hL : ∀ ω, τ ω ≤ L) (o : Fin N) (ω : Ω) :
    Readiness.preparatoryCount E τ o ω ≤ ⌊(L : ℝ) / E.mind.pause false⌋₊ + 1 := by
  have hsub : Readiness.preparatoryMarks E τ o ω ⊆
      (Finset.range (⌊(L : ℝ) / E.mind.pause false⌋₊ + 1) : Set ℕ) := by
    rintro k ⟨t, he, ht⟩
    have hf : (E.supportHistory ω).finiteEvent L false k = some (t, o) := by
      rw [physicalGlobal_event_eq]
      exact (censorNativeEvent_some _ _ _).mpr ⟨he, ht.le.trans (hL ω)⟩
    have hb := native_event_index_cap
      (((E.supportHistory ω).toFinite L).observe
        ((E.supportHistory ω).toFinite L).coupledPath false) hf
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
  calc Readiness.preparatoryCount E τ o ω
      ≤ (Finset.range (⌊(L : ℝ) / E.mind.pause false⌋₊ + 1) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = _ := by rw [Set.ncard_coe_finset, Finset.card_range]

private theorem onset_measurable {E : StateExperiment Ω N n T Λ J} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable (fun ω ↦ (τ ω : ℝ)) := by
  have hm : Measurable τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0
  exact hm.subtype_coe

private theorem onset_integrable (E : StateExperiment Ω N n T Λ J) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (L : ℝ≥0) (hL : ∀ ω, τ ω ≤ L) : Integrable (fun ω ↦ (τ ω : ℝ)) E.ground.μ := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  refine Integrable.of_bound (onset_measurable hτ).aestronglyMeasurable (L : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (τ ω).coe_nonneg]
  exact_mod_cast hL ω

private theorem count_integrable (E : StateExperiment Ω N n T Λ J) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (L : ℝ≥0) (hL : ∀ ω, τ ω ≤ L) (o : Fin N) :
    Integrable (fun ω ↦ (Readiness.preparatoryCount E τ o ω : ℝ)) E.ground.μ := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hm : Measurable (fun ω ↦ (Readiness.preparatoryCount E τ o ω : ℝ)) :=
    measurable_from_nat.comp (Readiness.preparatory_count_measurable E hτ L hL o)
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((⌊(L : ℝ) / E.mind.pause false⌋₊ + 1 : ℕ) : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast preparatory_count_le E τ L hL o ω

/-- 24.10, clause 29 (RD6.1), on every admitted own-noise mind: the declared cost
coordinates have finite expectations under their stated integrability. Hypotheses: `E` is an
original admitted own-noise `StateExperiment` (gain, values, focus, acts and all causal
returns native); the onset `τ` is a stopping time of its common filtration (`hτ`), bounded by
the deterministic `L` (`hL`), as the bounded stopping onset of the source. Conclusions: (1)
elapsed preparation time `τ` has finite expectation, between `0` and `L`; (2) for every output
`o` the actual strict pre-onset count `𝔑_o` has finite expectation, between `0` and the
refractory cap `⌊L/θ⌋+1` derived from V's pause `θ` (no count premise); (3) for every primary
value coordinate `b` the delivered cost `𝔊_b = ∫_0^τ κ_b(u_B)` is measurable, so its stated
integrability is exactly finiteness of its expected magnitude, and under it its expectation is a
finite real bounded by that magnitude. Integrability of `𝔊_b` is the stated premise; it is not
inferred from the finite horizon. Supplied steps: none. -/
@[clause "24.10" 29]
theorem result_24_10_29_L706 (E : StateExperiment Ω N n T Λ J) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (L : ℝ≥0) (hL : ∀ ω, τ ω ≤ L) :
    (Integrable (fun ω ↦ (τ ω : ℝ)) E.ground.μ ∧
      ∫⁻ ω, ‖(τ ω : ℝ)‖ₑ ∂E.ground.μ < ⊤ ∧
      0 ≤ ∫ ω, (τ ω : ℝ) ∂E.ground.μ ∧ ∫ ω, (τ ω : ℝ) ∂E.ground.μ ≤ L) ∧
    (∀ o : Fin N, Integrable (fun ω ↦ (Readiness.preparatoryCount E τ o ω : ℝ)) E.ground.μ ∧
      ∫⁻ ω, ‖(Readiness.preparatoryCount E τ o ω : ℝ)‖ₑ ∂E.ground.μ < ⊤ ∧
      0 ≤ ∫ ω, (Readiness.preparatoryCount E τ o ω : ℝ) ∂E.ground.μ ∧
      ∫ ω, (Readiness.preparatoryCount E τ o ω : ℝ) ∂E.ground.μ ≤
        ((⌊(L : ℝ) / E.mind.pause false⌋₊ + 1 : ℕ) : ℝ)) ∧
    ∀ b : Fin n, Measurable (Readiness.deliveredCost E τ b) ∧
      (Integrable (Readiness.deliveredCost E τ b) E.ground.μ ↔
        ∫⁻ ω, ‖Readiness.deliveredCost E τ b ω‖ₑ ∂E.ground.μ < ⊤) ∧
      (Integrable (Readiness.deliveredCost E τ b) E.ground.μ →
        |∫ ω, Readiness.deliveredCost E τ b ω ∂E.ground.μ| ≤
          ∫ ω, |Readiness.deliveredCost E τ b ω| ∂E.ground.μ ∧
        ENNReal.ofReal (∫ ω, |Readiness.deliveredCost E τ b ω| ∂E.ground.μ) =
          ∫⁻ ω, ‖Readiness.deliveredCost E τ b ω‖ₑ ∂E.ground.μ) := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  refine ⟨?_, fun o ↦ ?_, fun b ↦ ?_⟩
  · have hi := onset_integrable E hτ L hL
    refine ⟨hi, hi.2, integral_nonneg fun ω ↦ (τ ω).coe_nonneg, ?_⟩
    calc ∫ ω, (τ ω : ℝ) ∂E.ground.μ ≤ ∫ _ω, (L : ℝ) ∂E.ground.μ :=
          integral_mono hi (integrable_const _) fun ω ↦ by exact_mod_cast hL ω
      _ = L := by simp
  · have hi := count_integrable E hτ L hL o
    refine ⟨hi, hi.2, integral_nonneg fun ω ↦ Nat.cast_nonneg _, ?_⟩
    calc ∫ ω, (Readiness.preparatoryCount E τ o ω : ℝ) ∂E.ground.μ
        ≤ ∫ _ω, ((⌊(L : ℝ) / E.mind.pause false⌋₊ + 1 : ℕ) : ℝ) ∂E.ground.μ :=
          integral_mono hi (integrable_const _) fun ω ↦
            Nat.cast_le.mpr (preparatory_count_le E τ L hL o ω)
      _ = _ := by simp
  · have hm := Readiness.delivered_cost_measurable E hτ L hL b
    refine ⟨hm, ⟨fun h ↦ h.2, fun h ↦ ⟨hm.aestronglyMeasurable, h⟩⟩, fun h ↦
      ⟨abs_integral_le_integral_abs, ?_⟩⟩
    rw [ofReal_integral_eq_lintegral_ofReal h.abs (Filter.Eventually.of_forall fun ω ↦ abs_nonneg _)]
    congr 1
    funext ω
    rw [← ofReal_norm, Real.norm_eq_abs]

/-- 24.10, clause 30 (RD6.1 with RD21.8), on every admitted own-noise mind: a signed
performance functional retains its declared cost and success accounting. Hypotheses: `E` is an
original admitted own-noise `StateExperiment` (every mechanism native), `Q` its finite
calibrated cue/implication/answer instrument with bar `bar` and clearance `clearance`; the onset
`τ` is a stopping time (`hτ`) bounded by `L` (`hL`); `H` is the post-onset deadline. The declared
functional `P` takes arbitrary real signed weights: `wTime` on elapsed preparation time `τ`,
`wCost b` on each delivered primary cost `𝔊_b = ∫_0^τ κ_b(u_B)`, `wCount o` on each output's strict
pre-onset count `𝔑_o`, `wAnswer` on the actual post-onset answer by `τ+H` and `wInterp` on the
actual post-onset interpretation by `τ+H` (the false alarm when `E` is the control arm). The only
integrability premise is the stated one, `hcost`: each delivered cost with a nonzero weight is
integrable. Conclusions: `P` has finite expectation, and its expectation is exactly the declared
signed combination of the expected time, the expected delivered costs, the expected counts, the
actual answer probability and the actual interpretation probability; nothing is averaged into
another scalar and no cost is dropped. Supplied steps: none. -/
@[clause "24.10" 30]
theorem result_24_10_30_L706 (E : StateExperiment Ω N n T Λ J) (Q : Readiness.Instrument N)
    (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (L : ℝ≥0) (hL : ∀ ω, τ ω ≤ L) (H : ℝ≥0)
    (wTime : ℝ) (wCost : Fin n → ℝ) (wCount : Fin N → ℝ) (wAnswer wInterp : ℝ)
    (hcost : ∀ b, wCost b ≠ 0 → Integrable (Readiness.deliveredCost E τ b) E.ground.μ) :
    let A : Set Ω := {ω | Readiness.answerTimeFrom E Q bar clearance τ ω ≤
      ((τ ω + H : ℝ≥0) : WithTop ℝ≥0)}
    let F : Set Ω := {ω | Readiness.understandingTimeFrom E Q bar clearance τ ω ≤
      ((τ ω + H : ℝ≥0) : WithTop ℝ≥0)}
    let P : Ω → ℝ := fun ω ↦ wTime * (τ ω : ℝ) +
      ∑ b, wCost b * Readiness.deliveredCost E τ b ω +
      ∑ o, wCount o * (Readiness.preparatoryCount E τ o ω : ℝ) +
      wAnswer * A.indicator 1 ω + wInterp * F.indicator 1 ω
    Integrable P E.ground.μ ∧
      ∫ ω, P ω ∂E.ground.μ = wTime * ∫ ω, (τ ω : ℝ) ∂E.ground.μ +
        ∑ b, wCost b * ∫ ω, Readiness.deliveredCost E τ b ω ∂E.ground.μ +
        ∑ o, wCount o * ∫ ω, (Readiness.preparatoryCount E τ o ω : ℝ) ∂E.ground.μ +
        wAnswer * E.ground.μ.real A + wInterp * E.ground.μ.real F := by
  intro A F P
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨hA, hF⟩ := Readiness.after_events_measurable E Q bar clearance hτ H
  have h1 : Integrable (fun ω ↦ wTime * (τ ω : ℝ)) E.ground.μ :=
    (onset_integrable E hτ L hL).const_mul wTime
  have hb (b : Fin n) : Integrable (fun ω ↦ wCost b * Readiness.deliveredCost E τ b ω)
      E.ground.μ := by
    by_cases hw : wCost b = 0
    · simp only [hw, zero_mul]
      exact integrable_zero _ _ _
    · exact (hcost b hw).const_mul _
  have ho (o : Fin N) : Integrable (fun ω ↦ wCount o * (Readiness.preparatoryCount E τ o ω : ℝ))
      E.ground.μ := (count_integrable E hτ L hL o).const_mul _
  have h2 : Integrable (fun ω ↦ ∑ b, wCost b * Readiness.deliveredCost E τ b ω) E.ground.μ :=
    integrable_finsetSum _ fun b _ ↦ hb b
  have h3 : Integrable (fun ω ↦ ∑ o, wCount o * (Readiness.preparatoryCount E τ o ω : ℝ))
      E.ground.μ := integrable_finsetSum _ fun o _ ↦ ho o
  have h4 : Integrable (fun ω ↦ wAnswer * A.indicator 1 ω) E.ground.μ :=
    ((integrable_const (1 : ℝ)).indicator hA).const_mul _
  have h5 : Integrable (fun ω ↦ wInterp * F.indicator 1 ω) E.ground.μ :=
    ((integrable_const (1 : ℝ)).indicator hF).const_mul _
  have h12 : Integrable (fun ω ↦ wTime * (τ ω : ℝ) +
      ∑ b, wCost b * Readiness.deliveredCost E τ b ω) E.ground.μ := h1.add h2
  have h123 : Integrable (fun ω ↦ wTime * (τ ω : ℝ) +
      ∑ b, wCost b * Readiness.deliveredCost E τ b ω +
      ∑ o, wCount o * (Readiness.preparatoryCount E τ o ω : ℝ)) E.ground.μ := h12.add h3
  have h1234 : Integrable (fun ω ↦ wTime * (τ ω : ℝ) +
      ∑ b, wCost b * Readiness.deliveredCost E τ b ω +
      ∑ o, wCount o * (Readiness.preparatoryCount E τ o ω : ℝ) +
      wAnswer * A.indicator 1 ω) E.ground.μ := h123.add h4
  refine ⟨h1234.add h5, ?_⟩
  change ∫ ω, (wTime * (τ ω : ℝ) + ∑ b, wCost b * Readiness.deliveredCost E τ b ω +
      ∑ o, wCount o * (Readiness.preparatoryCount E τ o ω : ℝ) +
      wAnswer * A.indicator 1 ω + wInterp * F.indicator 1 ω) ∂E.ground.μ = _
  rw [integral_add h1234 h5, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_finsetSum _ fun b _ ↦ hb b, integral_finsetSum _ fun o _ ↦ ho o]
  have hA' : MeasurableSet A := hA
  have hF' : MeasurableSet F := hF
  simp only [integral_const_mul, integral_indicator_one hA', integral_indicator_one hF']

/-- 24.10, clause 31 (RD6.1 with RD7's specified acquired inspection routine), on the fully
specified positive-noise family whose acquired entering values are the source's declared
premise: the acquired checking routine prepares, solicits its evidence and answers through its
actual native races. The mind (`A641Practice.Preparation.experiment`) has six contents, two
value elements, moving surprise gain, full II/III writers, D4 traces, native IV focus and V acts,
54 original independent Brownian sources with positive constant amplitude `noise`, activity
reflected at zero only, and causal returns of its own acts; `prep` is the acquired preparation,
`probe` the change it is tested on, `changed` the changed (`true`) or control (`false`) arm, `cost`
the checking act's received cost. Hypotheses: `0 < motion`, `0 < upper`, `0 < p`. Conclusion: there
are a learned-motion scale `ε ≤ 10⁻⁶` with `100ε < motion` and a noise `0 < noise < upper` such that
for every cost in `[0,1]` and all `prep, probe, changed`: on one measurable event of probability at
least `1-p`, (prepares) the first native focus and the first native act both select the checking
content `favored prep` at time `0`, strictly before onset `1`, so the act is a preparatory mark; (its
return lands) the received input at `1/5` is the act's primary cost return, and the surprise gain
at `1/5` strictly exceeds its value without that return; (solicits its evidence) through the whole
horizon the cue carrier `2` is received at intensity 10 exactly after onset in the changed arm, and
the implication carrier `3` exactly after onset in the changed arm when the preparation solicited
it (`prep = probe`); (learning keeps moving, small) relations stay below `100ε` and every value
moves by less than `3ε`. And (answers through native races) the matched changed arm answers after
onset `1` by the horizon with probability at least `1-p` (an actual V mark with cue and implication
concurrently above `.21`), while the unmatched changed arm and every control arm interpret with
probability at most `p`. Supplied steps: none; the acquired entering values are the printed premise
of the construction. -/
@[clause "24.10" 31]
theorem result_24_10_31_L706 (B : EquationGround Ω A641Practice.Preparation.Coord)
    (hB : CompletedEquationGround B) {motion upper p : ℝ}
    (hm : 0 < motion) (hu : 0 < upper) (hp : 0 < p) :
    ∃ ε, ∃ he : 0 < ε, ∃ noise, ∃ hn : 0 < noise,
      ε ≤ 1/1000000 ∧ 100*ε < motion ∧ noise < upper ∧
      ∀ cost (hc : cost ∈ Icc (0:ℝ) 1) (prep probe changed : Bool),
        let E := A641Practice.Preparation.experiment B hB ε noise he hn cost hc prep probe changed;
        (∃ good : Set Ω, MeasurableSet good ∧ 1 - p ≤ B.μ.real good ∧ ∀ z ∈ good,
          (((E.supportHistory z).native A641Practice.Preparation.horizon true).search 0).event =
              some (0, A641Practice.Preparation.favored prep) ∧
            (((E.supportHistory z).native A641Practice.Preparation.horizon false).search 0).event =
              some (0, A641Practice.Preparation.favored prep) ∧
            0 ∈ Readiness.preparatoryMarks E (fun _ ↦ 1) (A641Practice.Preparation.favored prep) z ∧
            (E.supportHistory z).input (1/5) =
              A641Practice.Preparation.primary cost (Sum.inl (A641Practice.Preparation.favored prep)) ∧
            (E.supportHistory z).data.gain (fun a b ↦
                |assembledResidual (E.supportHistory z).data 0 ((E.supportHistory z).state (1/5)) a b|) <
              (E.supportHistory z).data.gain (fun a b ↦
                |assembledResidual (E.supportHistory z).data ((E.supportHistory z).input (1/5))
                  ((E.supportHistory z).state (1/5)) a b|) ∧
            (∀ t ∈ Icc (0:ℝ) (3/2),
              (E.supportHistory z).input t 2 = (if changed ∧ 1 ≤ t then 10 else 0) ∧
              (E.supportHistory z).input t 3 = (if changed ∧ 1 ≤ t ∧ prep = probe then 10 else 0)) ∧
            ∀ t ∈ Icc (0:ℝ) (3/2), (∀ i j, |mindRelation ((E.supportHistory z).state t) i j| < 100*ε) ∧
              ∀ i b, |mindValue ((E.supportHistory z).state t) i b () -
                mindValue ((E.supportHistory z).state 0) i b ()| < 3*ε) ∧
        (changed = true → prep = probe → 1 - p ≤ B.μ.real (Readiness.answeredFrom E
          A641Practice.Preparation.instrument (1/5) (1/100) (fun _ ↦ 1) A641Practice.Preparation.horizon)) ∧
        (changed = true → prep ≠ probe → B.μ.real (Readiness.understoodFrom E
          A641Practice.Preparation.instrument (1/5) (1/100) (fun _ ↦ 1) A641Practice.Preparation.horizon) ≤ p) ∧
        (changed = false → B.μ.real (Readiness.understoodFrom E
          A641Practice.Preparation.instrument (1/5) (1/100) (fun _ ↦ 1) A641Practice.Preparation.horizon) ≤ p) := by
  obtain ⟨ε, he, he₁, hmotion⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000000 ∧ 100*ε < motion :=
    ⟨min (1/1000000:ℝ) (motion/100)/2, half_pos (lt_min (by norm_num) (by positivity)),
      by linarith [min_le_left (1/1000000:ℝ) (motion/100)],
      by linarith [min_le_right (1/1000000:ℝ) (motion/100)]⟩
  obtain ⟨noise,hn,hupper,hprice⟩ := A641Practice.Preparation.noise_choice he hp hu
  have hpmin : min 1 (108*Real.exp (-(ε^2/(3*noise^2)))) < p := (min_le_right _ _).trans_lt hprice
  refine ⟨ε,he,noise,hn,he₁,hmotion,hupper,fun cost hc prep probe changed ↦ ?_⟩
  refine ⟨?_, fun hch hsame ↦ ?_, fun hch hdiff ↦ ?_, fun hch ↦ ?_⟩
  · obtain ⟨good,hgm,hgp,hg⟩ := A641Practice.Preparation.driver_event B hB ε noise he hn cost hc
      prep probe changed he
    refine ⟨good, hgm, by linarith, fun z hz ↦ ?_⟩
    obtain ⟨hV, hIV, hret, hgain, hsmall, -⟩ := A641Practice.Preparation.run_certificate B hB he hn
      he₁ cost hc prep probe changed (hg z hz).1 (fun t ht c ↦ ((hg z hz).2 t ht c).le)
    refine ⟨hIV, hV, ?_, hret, hgain, fun t ht ↦ ?_, fun t ht ↦ ⟨fun i j ↦ ?_, (hsmall t ht).2⟩⟩
    · refine ⟨0, ?_, by norm_num⟩
      rw [physicalGlobal_native_event, physicalGlobal_event_eq] at hV
      exact ((censorNativeEvent_some _ _ _).mp hV).1
    · obtain ⟨-, -, h2, h3⟩ := A641Practice.Preparation.actual_inputs B hB ε noise he hn cost hc
        prep probe changed (hg z hz).1 ht
      exact ⟨h2, h3⟩
    · have hcomp := norm_le_pi_norm (A641Practice.Preparation.relationBank
        ((A641Practice.Preparation.experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
          |>.state t)) (i, j)
      rw [Real.norm_eq_abs] at hcomp
      exact hcomp.trans_lt (hsmall t ht).1
  · have hh := A641Practice.Preparation.response_probability B hB ε noise he hn cost hc prep probe
      changed he₁ hch hsame
    linarith
  · exact (A641Practice.Preparation.false_probability B hB ε noise he hn cost hc prep probe changed
      he₁ (Or.inr hdiff)).trans hpmin.le
  · exact (A641Practice.Preparation.false_probability B hB ε noise he hn cost hc prep probe changed
      he₁ (Or.inl hch)).trans hpmin.le

end
end MindFormal.A705SupportPrograms

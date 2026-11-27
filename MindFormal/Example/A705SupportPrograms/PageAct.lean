import MindFormal.Example.A705SupportPrograms.PageProbe

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 2's learned choice: V's first act after the probe opens is the taught address,
by the deadline, from V's own race. No act occurs after blank age `.1` before the probe, so V is
ready; the offered content and the other address never reach the act bar; the taught address
does by `.08`. The entering state of the computation is the gate bank's. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A native schedule's `m`-th event, if any, is at time at least `m` pauses. -/
theorem event_time_ge {N : ℕ} {g f : ℝ → Fin N → ℝ} {B θ : ℝ} (S : NativeSchedule g f B θ) :
    ∀ m τ i, (S.search m).event = some (τ, i) → m * θ ≤ τ := by
  intro m
  induction m with
  | zero => intro τ i he; have := ((S.search 0).attained τ i he).1; rw [S.initial_release] at this; simpa
  | succ m ih =>
    intro τ i he
    cases hm : (S.search m).event with
    | none => rw [S.terminal m hm] at he; cases he
    | some p =>
      have h1 := ih p.1 p.2 hm
      have h2 := ((S.search (m + 1)).attained τ i he).1
      rw [S.next_release m p.1 p.2 hm] at h2
      push_cast; linarith

/-- Events are chronological: a later event is at least one pause after an earlier one. -/
theorem event_time_mono {N : ℕ} {g f : ℝ → Fin N → ℝ} {B θ : ℝ} (S : NativeSchedule g f B θ)
    {m m' : ℕ} (hmm : m < m') {τ τ' : ℝ} {i i' : Fin N}
    (he : (S.search m).event = some (τ, i)) (he' : (S.search m').event = some (τ', i')) :
    τ + θ ≤ τ' := by
  induction m' generalizing τ' i' with
  | zero => omega
  | succ m' ih =>
    cases hm : (S.search m').event with
    | none => rw [S.terminal m' hm] at he'; cases he'
    | some p =>
      have h2 := ((S.search (m' + 1)).attained τ' i' he').1
      rw [S.next_release m' p.1 p.2 hm] at h2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmm with hlt | heq
      · have := ih hlt hm
        linarith [S.positive_pause]
      · subst heq
        rw [he] at hm
        cases hm
        linarith

/-- Some slot of a native schedule on a finite horizon is empty. -/
theorem event_none_exists {N : ℕ} {g f : ℝ → Fin N → ℝ} {B θ : ℝ} (S : NativeSchedule g f B θ) :
    ∃ m, (S.search m).event = none := by
  obtain ⟨m, hm⟩ := exists_nat_gt (B / θ)
  refine ⟨m, ?_⟩
  cases he : (S.search m).event with
  | none => rfl
  | some p =>
    have h1 := event_time_ge S m p.1 p.2 he
    have h2 := ((S.search m).attained p.1 p.2 he).2.1
    have hθ := S.positive_pause
    rw [div_lt_iff₀ hθ] at hm
    linarith

/-- After an empty slot every later slot is empty. -/
theorem event_none_from {N : ℕ} {g f : ℝ → Fin N → ℝ} {B θ : ℝ} (S : NativeSchedule g f B θ)
    {a : ℕ} (ha : (S.search a).event = none) : ∀ j, a ≤ j → (S.search j).event = none := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ha
  | succ j _ ih => exact S.terminal j ih

variable {Ω : Type*} [MeasurableSpace Ω] (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
  (W : ConstructedWorld (PageFamily.mind (PageBank.parameters ς hς)) G) (ω : Ω)

local notation "run" => StateExperiment.supportHistory
  (PageBank.experimentWorld noProgram ς hς G hG H W) ω

variable {k k' : Fin 3}

/-- The learned choice. Given the pulse hypotheses and that the late input holds through any
time before which no act has entered the probe window, V's first act at or after the probe's
opening is the taught address `k`, at a time `τ ∈ [t_probe, t_deadline]`; every earlier act is
before blank age `.1`; and the late hypotheses hold through `τ`. -/
theorem probe_act (hP : PulseHyp ς hς G hG H W ω k k') (B : ℝ≥0) (hB : tDead ≤ B)
    (hlate : ∀ T, tBlank ≤ T → T ≤ tDead →
      (∀ m τ i, (((run).native B false).search m).event = some (τ, i) → τ < T → τ < tProbe) →
      LateInput T (run)) :
    ∃ m τ, (((run).native B false).search m).event = some (τ, k) ∧ τ ∈ Icc tProbe tDead ∧
      (∀ m' < m, ∃ τ' i', (((run).native B false).search m').event = some (τ', i') ∧
        τ' < tBlank + 1 / 10) ∧
      LateHyp ς hς G hG H W ω k k' τ := by
  classical
  let S := (run).native B false
  have hθ : (run).pause false = 1 / 5 := rfl
  have hex : ∃ m, (S.search m).event = none ∨ ∃ τ i, (S.search m).event = some (τ, i) ∧ tProbe ≤ τ := by
    obtain ⟨m, hm⟩ := event_none_exists S
    exact ⟨m, Or.inl hm⟩
  let k0 := Nat.find hex
  have hk0 := Nat.find_spec hex
  have hbefore : ∀ m < k0, ∃ τ i, (S.search m).event = some (τ, i) ∧ τ < tProbe := by
    intro m hm
    have hn := Nat.find_min hex hm
    push Not at hn
    cases he : (S.search m).event with
    | none => exact absurd he hn.1
    | some p => exact ⟨p.1, p.2, rfl, hn.2 p.1 p.2 he⟩
  -- the late hypotheses through any `T` with no act in `[tProbe, T)`
  have hlateHyp : ∀ T, tBlank ≤ T → T ≤ tDead →
      (∀ m τ i, (S.search m).event = some (τ, i) → τ < T → τ < tProbe) →
      LateHyp ς hς G hG H W ω k k' T := fun T h1 h2 h3 ↦ ⟨hP, h1, h2, hlate T h1 h2 h3⟩
  -- events at index at least `k0` lie at or after `tProbe`
  have hafter : ∀ m, k0 ≤ m → ∀ τ i, (S.search m).event = some (τ, i) → tProbe ≤ τ := by
    intro m hm τ i he
    rcases hk0 with hn | ⟨τ0, i0, he0, hτ0⟩
    · rcases eq_or_lt_of_le hm with heq | hlt
      · rw [← heq] at he; rw [he] at hn; cases hn
      · rw [event_none_from S hn m hm] at he; cases he
    · rcases eq_or_lt_of_le hm with heq | hlt
      · rw [← heq] at he; rw [he] at he0; cases he0; exact hτ0
      · have := event_time_mono S hlt he0 he
        linarith [S.positive_pause]
  -- earlier events are before blank age `.1`
  have hearly : ∀ m < k0, ∃ τ i, (S.search m).event = some (τ, i) ∧ τ < tBlank + 1 / 10 := by
    intro m hm
    obtain ⟨τ, i, he, hτ⟩ := hbefore m hm
    refine ⟨τ, i, he, ?_⟩
    by_contra hge
    push Not at hge
    have hL := hlateHyp τ (by linarith) (by linarith [show tProbe ≤ tDead by unfold tDead; linarith])
      (fun m' τ' i' he' hτ' ↦ hτ'.trans hτ)
    have hs := blank_scores ς hς G hG H W ω hL ⟨hge, le_rfl⟩ hτ.le i
    have ha := ((S.search m).attained τ i he).2.2
    change 0 ≤ (run).reads.output (physicalReadState i ((run).realPath τ)) - (3 / 10 : ℝ) at ha
    linarith
  have hrel : S.release k0 ≤ tProbe := by
    rcases Nat.eq_zero_or_pos k0 with h0 | hpos
    · rw [h0, S.initial_release]; unfold tProbe dTeach; norm_num
    · obtain ⟨τ, i, he, hτ⟩ := hearly (k0 - 1) (by omega)
      have := S.next_release (k0 - 1) τ i he
      rw [Nat.sub_add_cancel hpos] at this
      rw [this, hθ]; rw [tProbe_eq]; linarith
  have hpd : tProbe ≤ tDead := by unfold tDead; linarith
  have hdl : tDead ∈ Icc (S.release k0) (B : ℝ) := ⟨hrel.trans hpd, hB⟩
  -- the late hypotheses through `tDead` whenever no event of index `k0` is before it
  have hLdead : (∀ τ i, (S.search k0).event = some (τ, i) → tDead ≤ τ) →
      LateHyp ς hς G hG H W ω k k' tDead := by
    intro h0
    refine hlateHyp tDead (by rw [tDead_eq]; linarith) le_rfl ?_
    intro m τ i he hτ
    rcases lt_or_ge m k0 with hlt | hge
    · obtain ⟨τ', i', he', hτ'⟩ := hbefore m hlt
      rw [he] at he'; cases he'; exact hτ'
    · rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq] at he; linarith [h0 τ i he]
      · cases he0 : (S.search k0).event with
        | none =>
          rw [event_none_from S he0 m hge] at he; cases he
        | some p =>
          have := event_time_mono S hgt he0 he
          linarith [h0 p.1 p.2 he0, S.positive_pause]
  cases he0 : (S.search k0).event with
  | none =>
    exfalso
    have hL := hLdead (fun τ i he ↦ by rw [he0] at he; cases he)
    have hsc := probe_deadline_score ς hς G hG H W ω hL
    have hd := (S.search k0).deferred he0 tDead hdl k
    change (run).reads.output (physicalReadState k ((run).realPath tDead)) - (3 / 10 : ℝ) < 0 at hd
    linarith
  | some p =>
    obtain ⟨τ0, i0⟩ := p
    have hτp : tProbe ≤ τ0 := hafter k0 le_rfl τ0 i0 he0
    have hτd : τ0 ≤ tDead := by
      by_contra hgt
      push Not at hgt
      have hL := hLdead (fun τ i he ↦ by rw [he0] at he; cases he; exact hgt.le)
      have hsc := probe_deadline_score ς hς G hG H W ω hL
      have hd := (S.search k0).earliest τ0 i0 he0 tDead hdl.1 hgt k
      change (run).reads.output (physicalReadState k ((run).realPath tDead)) - (3 / 10 : ℝ) < 0 at hd
      linarith
    have hL : LateHyp ς hς G hG H W ω k k' τ0 := by
      refine hlateHyp τ0 (by rw [tProbe_eq] at hτp; linarith) hτd ?_
      intro m τ i he hτ
      rcases lt_or_ge m k0 with hlt | hge
      · obtain ⟨τ', i', he', hτ'⟩ := hbefore m hlt
        rw [he] at he'; cases he'; exact hτ'
      · rcases eq_or_lt_of_le hge with heq | hgt
        · rw [← heq] at he; rw [he] at he0; cases he0; linarith
        · have := event_time_mono S hgt he0 he
          linarith [S.positive_pause]
    have ha := ((S.search k0).attained τ0 i0 he0).2.2
    change 0 ≤ (run).reads.output (physicalReadState i0 ((run).realPath τ0)) - (3 / 10 : ℝ) at ha
    have hw := probe_wrong_scores ς hς G hG H W ω hL hτp ⟨hτp, le_rfl⟩
    have hi0 : i0 = k := by
      rcases fin3_cases hP.hk hP.hk' hP.hkk i0 with h | h | h
      · subst h; linarith [hw.1]
      · exact h
      · subst h; linarith [hw.2]
    subst hi0
    exact ⟨k0, τ0, he0, ⟨hτp, hτd⟩, fun m hm ↦ hearly m hm, hL⟩

end
end MindFormal.A705SupportPrograms.Page

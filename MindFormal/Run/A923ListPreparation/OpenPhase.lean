import MindFormal.Run.A897RecallCompletion.LiteralCutoffs

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The list read with its target comparison on the half-open phase
`[s, stop)`. Attention `q = 1[y = i within the last ρ]` is half-open, so a
phase of length `ρ` beginning at an actual IV event loses its pulse exactly at
the phase end. Activity is continuous, so the endpoint value follows from the
open interval; no extra return or pointwise endpoint price is required. -/
namespace MindFormal.A923ListPreparation
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
  A881NativeBudgets A897RecallCompletion
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem activityPath_continuous (a : A) (i : Fin (N a)) (ω : Ω) :
    Continuous (activityPath E a i ω) := by
  change Continuous fun s : ℝ ↦ E.observed.path a s.toNNReal ω (.inr (.inl i))
  exact (continuous_apply _).comp ((E.observed.continuous a ω).comp continuous_real_toNNReal)

theorem listTrajectory_continuous (ν x b : ℝ) : Continuous (listTrajectory ν x b) := by
  unfold listTrajectory
  fun_prop

/-- The printed tracking bound with the target comparison on `[s, t)` only. -/
theorem native_open_list_tracking (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 32 →
      ∀ x target e₀ dT b : ℝ, 0 ≤ e₀ → 0 ≤ dT → 0 ≤ b →
      |activityPath E a i ω s - x| ≤ e₀ →
      (∀ u ∈ Ico s t, |targetPath E a i ω u - target| ≤ dT) →
      (∀ u ∈ Icc s t, |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
      |activityPath E a i ω t -
        listTrajectory (E.observed.member a).activity.ν x target (t - s)| ≤ e₀ + dT + 4 * b := by
  filter_upwards [native_list_tracking E a i hlo hup]
    with ω htrack s t hs hst ht x target e₀ dT b he₀ hdT hb hinit htarget hnoise
  let f : ℝ → ℝ := fun u ↦
    |activityPath E a i ω u - listTrajectory (E.observed.member a).activity.ν x target (u - s)|
  have hf : Continuous f :=
    ((activityPath_continuous E a i ω).sub
      ((listTrajectory_continuous _ x target).comp (continuous_id.sub continuous_const))).abs
  rcases hst.eq_or_lt with rfl | hlt
  · have h0 : listTrajectory (E.observed.member a).activity.ν x target (s - s) = x := by
      simp [listTrajectory]
    rw [h0]
    linarith
  · have hsub : Ico s t ⊆ {u | f u ≤ e₀ + dT + 4 * b} := by
      intro u hu
      exact htrack s u hs hu.1 (hu.2.le.trans ht) x target e₀ dT b he₀ hdT hb hinit
        (fun v hv ↦ htarget v ⟨hv.1, hv.2.trans_lt hu.2⟩)
        (fun v hv ↦ hnoise v ⟨hv.1, hv.2.trans hu.2.le⟩)
    have hcl := closure_minimal hsub (isClosed_le hf continuous_const)
    rw [closure_Ico hlt.ne] at hcl
    exact hcl ⟨hst, le_rfl⟩

/-- Both printed V implications for the first actual slot after a phase
start, with the target comparison on `[s, stop)`. -/
theorem native_open_list_phase (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ (e : ℝ≥0), e ≤ 32 → ∀ s : ℝ, 0 ≤ s →
      s + (E.observed.member a).pause false < e →
      E.observed.release a ω false ≤ s + (E.observed.member a).pause false →
      ∀ x target e₀ dT b : ℝ, 0 ≤ e₀ → 0 ≤ dT → 0 ≤ b →
      x + (e₀ + dT + 4 * b) < (E.observed.member a).reads.actionBar →
      (E.observed.member a).reads.outputs i = true →
      |activityPath E a i ω s - x| ≤ e₀ →
      (∀ u ∈ Ico s (phaseStop (nativeClock E a e ω false) s),
        |targetPath E a i ω u - target| ≤ dT) →
      (∀ u ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
        |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
      (∀ u ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
        nativeOutput E a ω i u.toNNReal = activityPath E a i ω u) →
      (∀ u ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
        ∀ j, j ≠ i → nativeActionGuard E a ω j u.toNNReal < 0) →
      let S := nativeClock E a e ω false
      let endpoint := listTrajectory (E.observed.member a).activity.ν x target ((e : ℝ) - s)
      let error := e₀ + dT + 4 * b
      ((E.observed.member a).reads.actionBar + error ≤ endpoint →
        ∃ t ∈ Icc s e, (S.search (phaseSlot S s)).event = some (t, i)) ∧
      ((∃ t, (S.search (phaseSlot S s)).event = some (t, i)) →
        (E.observed.member a).reads.actionBar - error ≤ endpoint) := by
  filter_upwards [native_open_list_tracking E a i hlo hup]
    with ω htrack e he s hs hroom hcarry x target e₀ dT b he₀ hdT hb
      hinitial hen hstart htarget hnoise houtput hrivals
  let S := nativeClock E a e ω false
  let error := e₀ + dT + 4 * b
  have hse : s ≤ e := by linarith [E.observed.pause_positive a false]
  have hstop := phaseStop_bounds S hse
  have ht (t : ℝ) (hst : t ∈ Icc s (phaseStop S s)) :
      |activityPath E a i ω t - listTrajectory (E.observed.member a).activity.ν x target (t - s)| ≤ error :=
    htrack s t hs hst.1 (hst.2.trans (hstop.2.trans (by exact_mod_cast he)))
      x target e₀ dT b he₀ hdT hb hstart
      (fun u hu ↦ htarget u ⟨hu.1, hu.2.trans_le hst.2⟩)
      (fun u hu ↦ hnoise u ⟨hu.1, hu.2.trans hst.2⟩)
  constructor
  · intro habove
    apply phaseSlot_event_of_qualified S i
    · exact (phaseSlot_release S hs).trans hroom.le
    · intro hnone
      have hsend : phaseStop S s = e := by simp [phaseStop, hnone]
      have heu : (e : ℝ) ∈ Icc s (phaseStop S s) := ⟨hse, hsend.symm.le⟩
      have hx := (abs_le.mp (ht e heu)).1
      change 0 ≤ residualGuard _ _ (e : ℝ) i
      rw [native_action_clock_guard E a e ω e ⟨e.coe_nonneg, le_rfl⟩,
        native_action_guard, hen, ite_eq_left rfl, houtput e heu]
      exact le_min (by dsimp [error] at hx ⊢; linarith)
        (by linarith)
    · intro t hst j hji
      rw [native_action_clock_guard E a e ω t ⟨hs.trans hst.1, hst.2.trans hstop.2⟩]
      exact (min_le_left _ _).trans_lt (hrivals t hst j hji)
  · rintro ⟨t, ht_event⟩
    change (S.search (phaseSlot S s)).event = some (t, i) at ht_event
    have ha := (S.search (phaseSlot S s)).attained t i ht_event
    have hst : t ∈ Icc s (phaseStop S s) :=
      ⟨phaseSlot_after S s t i ht_event, by simp [phaseStop, ht_event]⟩
    have hqual := ha.2.2
    change 0 ≤ residualGuard _ _ t i at hqual
    rw [native_action_clock_guard E a e ω t ⟨hs.trans hst.1, ha.2.1⟩,
      native_action_guard, hen, ite_eq_left rfl, houtput t hst] at hqual
    have hx := (abs_le.mp (ht t hst)).2
    have hm := listTrajectory_le_endpoints (x := x) (b := target)
      (E.observed.member a).activity.ν_pos.le (sub_nonneg.mpr hst.1)
      (show t - s ≤ (e : ℝ) - s by linarith [ha.2.1])
    have hm' : (E.observed.member a).reads.actionBar - error ≤
        max x (listTrajectory (E.observed.member a).activity.ν x target ((e : ℝ) - s)) := by
      linarith [(le_min_iff.mp hqual).1]
    rcases le_max_iff.mp hm' with h | h
    · exact False.elim (by dsimp [error] at h; linarith)
    · exact h

/-- The physical read contract with the target comparison on the half-open
phase `[s, stop)`; every other field is the checked list budget's. -/
structure OpenListPhaseBudget (a : A) (i : Fin (N a)) (D : ListPhaseModel)
    (remaining K p s : ℝ) (e : ℝ≥0) (ω : Ω) : Prop where
  rate : D.ν = (E.observed.member a).activity.ν
  bar : D.w = (E.observed.member a).reads.actionBar
  start : 12 ≤ s
  finish : e ≤ 32
  duration : (e : ℝ) - s = D.h
  pause_room : s + (E.observed.member a).pause false < e
  carry : E.observed.release a ω false ≤ s + (E.observed.member a).pause false
  input_positive : 0 < remaining + K * p
  enabled : (E.observed.member a).reads.outputs i = true
  initial : |activityPath E a i ω s - D.x| ≤ D.e₀
  targets : ∀ t ∈ Ico s (phaseStop (nativeClock E a e ω false) s),
    |targetPath E a i ω t - D.target remaining K p| ≤ D.dT
  noise : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    |innovationPath E a i ω t - innovationPath E a i ω s| ≤ D.bx
  output : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    nativeOutput E a ω i t.toNNReal = activityPath E a i ω t
  rivals : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    ∀ j, j ≠ i → nativeActionGuard E a ω j t.toNNReal < 0
  outside : ∀ k t, t ∈ Icc (12 : ℝ) 32 → eligibleSlot E a ω k t →
    t ∉ Icc s (e : ℝ) → nativeActionGuard E a ω i t.toNNReal < 0

/-- Both cutoff implications on the complete literal record from the
half-open read contract. -/
theorem native_open_literal_cutoffs (a : A) (word : Fin 12 → Fin (N a)) (j : Fin 12)
    (hlo : (E.normal.range a).lower (.inr (.inl (word j))) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl (word j))) = none) :
    ∀ᵐ ω ∂μ, ∀ (D : ListPhaseModel) (remaining K p s : ℝ) (e : ℝ≥0),
      OpenListPhaseBudget E a (word j) D remaining K p s e ω →
      (D.Z remaining ≤ K * p - D.Δ → ω ∈ literalRecall E a word j) ∧
      (ω ∈ literalRecall E a word j → D.Z remaining ≤ K * p + D.Δ) := by
  filter_upwards [native_open_list_phase E a (word j) hlo hup]
    with ω hω D remaining K p s e C
  have hs : 0 ≤ s := by linarith [C.start]
  have hinitial : D.x + (D.e₀ + D.dT + 4 * D.bx) < (E.observed.member a).reads.actionBar := by
    rw [← C.bar]
    exact D.initial_below
  have hphase := hω e C.finish s hs C.pause_room C.carry D.x (D.target remaining K p)
    D.e₀ D.dT D.bx D.e₀_nonnegative D.dT_nonnegative D.bx_nonnegative
    hinitial C.enabled C.initial C.targets C.noise C.output C.rivals
  have hcut := D.cutoff_implications remaining K p C.input_positive
  constructor
  · intro hz
    have hh := hcut.1 hz
    rw [C.rate, ← C.duration, C.bar] at hh
    obtain ⟨t, ht, hit⟩ := hphase.1 hh
    exact literalRecall_of_phase_event E a word j ω s e C.start C.finish _ t ht hit
  · intro hr
    have hf := literalRecall_first_phase E a word j ω s e C.start C.finish C.outside C.rivals hr
    have hh := hphase.2 hf
    apply hcut.2
    rw [C.rate, ← C.duration, C.bar]
    exact hh

end
end MindFormal.A923ListPreparation

import MindFormal.Run.A699Shared.NativeRace
import MindFormal.Run.A630TwoRaces.FirstTime
import MindFormal.Tools.A699Shared.SymmetricRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

theorem native_event_hits_min {m N : ℕ} {H : ℝ≥0} {α : ℝ}
    {g f : ℝ → Fin N → ℝ} (S : NativeSearch g f 0 H)
    (concept : Fin (m + 1) ↪ Fin N) (x : Fin (m + 1) → C(HorizonTime (H : ℝ), ℝ))
    (hq : ∀ t : HorizonTime (H : ℝ), ∀ k,
      0 ≤ g t k ↔ ∃ i, concept i = k ∧ α ≤ x i t)
    {t : ℝ} {k : Fin N} (he : S.event = some (t, k)) :
    ∃ i, concept i = k ∧ compactFirstHit H.coe_nonneg α (x i) = t.toNNReal ∧
      ∀ j, compactFirstHit H.coe_nonneg α (x i) ≤ compactFirstHit H.coe_nonneg α (x j) := by
  have ha := S.attained t k he
  let u : HorizonTime (H : ℝ) := ⟨t, ha.1, ha.2.1⟩
  obtain ⟨i, hi, hhit⟩ := (hq u k).mp ha.2.2
  have hmin (j) : horizonClock u ≤ compactFirstHit H.coe_nonneg α (x j) := by
    by_contra hn
    have hlt := lt_of_not_ge hn
    obtain ⟨v, hv, hh, _⟩ := compactFirstHit_attained H α (x j)
      (hlt.le.trans (horizonClock_le_horizon H u))
    change compactFirstHit H.coe_nonneg α (x j) = horizonClock v at hv
    have hvu : v < u := horizonClock_strictMono.lt_iff_lt.mp (hv ▸ hlt)
    exact (S.earliest t k he v v.property.1 hvu (concept j)).not_ge
      ((hq v (concept j)).mpr ⟨j, rfl, hh⟩)
  have htime : compactFirstHit H.coe_nonneg α (x i) = horizonClock u :=
    le_antisymm (compactFirstHit_le_of_hit H.coe_nonneg α (x i) u hhit) (hmin i)
  exact ⟨i, hi, htime, fun j ↦ htime ▸ hmin j⟩

/-- A native first action is exactly the strict smallest compact activity
hit whenever finite hit times do not tie. The output mask, activity-only
read and zero release are encoded by the qualification equivalence; the
native search still supplies all attainment and earliestness rules. -/
theorem native_strict_hit_iff {m N : ℕ} {H : ℝ≥0} {α : ℝ}
    {g f : ℝ → Fin N → ℝ} (S : NativeSearch g f 0 H)
    (concept : Fin (m + 1) ↪ Fin N) (x : Fin (m + 1) → C(HorizonTime (H : ℝ), ℝ))
    (hq : ∀ t : HorizonTime (H : ℝ), ∀ k,
      0 ≤ g t k ↔ ∃ i, concept i = k ∧ α ≤ x i t)
    (hnt : ∀ i j, compactFirstHit H.coe_nonneg α (x i) ≤ H →
      compactFirstHit H.coe_nonneg α (x i) = compactFirstHit H.coe_nonneg α (x j) → i = j)
    (i : Fin (m + 1)) :
    (∃ t, S.event = some (t, concept i)) ↔
      compactFirstHit H.coe_nonneg α (x i) ≤ H ∧
        ∀ j, j ≠ i → compactFirstHit H.coe_nonneg α (x i) <
          compactFirstHit H.coe_nonneg α (x j) := by
  constructor
  · rintro ⟨t, he⟩
    obtain ⟨j, hj, ht, hmin⟩ := native_event_hits_min S concept x hq he
    have hji : j = i := concept.injective hj
    subst j
    have hiH : compactFirstHit H.coe_nonneg α (x i) ≤ H := by
      rw [ht]
      exact ENNReal.coe_le_coe.mpr
        (Real.toNNReal_le_iff_le_coe.mpr (S.attained t (concept i) he).2.1)
    exact ⟨hiH, fun j hj ↦ lt_of_le_of_ne (hmin j)
      (fun heq ↦ hj (hnt i j hiH heq).symm)⟩
  · rintro ⟨hiH, hmin⟩
    obtain ⟨t, _, hh, _⟩ := compactFirstHit_attained H α (x i) hiH
    obtain ⟨s, k, he, _⟩ := native_qualified_by S t.property (concept i)
      ((hq t (concept i)).mpr ⟨i, rfl, hh⟩)
    obtain ⟨j, hj, _, hjmin⟩ := native_event_hits_min S concept x hq he
    have hji : j = i := by
      by_contra hn
      exact (hmin j hn).not_ge (hjmin i)
    exact ⟨s, by simpa only [← hj, hji] using he⟩

theorem native_any_hit_iff {m N : ℕ} {H : ℝ≥0} {α : ℝ}
    {g f : ℝ → Fin N → ℝ} (S : NativeSearch g f 0 H)
    (concept : Fin (m + 1) ↪ Fin N) (x : Fin (m + 1) → C(HorizonTime (H : ℝ), ℝ))
    (hq : ∀ t : HorizonTime (H : ℝ), ∀ k,
      0 ≤ g t k ↔ ∃ i, concept i = k ∧ α ≤ x i t) :
    (∃ i, compactFirstHit H.coe_nonneg α (x i) ≤ H) ↔ S.event ≠ none := by
  constructor
  · rintro ⟨i, hi⟩ hn
    obtain ⟨t, _, hh, _⟩ := compactFirstHit_attained H α (x i) hi
    exact (S.deferred hn t t.property (concept i)).not_ge
      ((hq t (concept i)).mpr ⟨i, rfl, hh⟩)
  · intro hn
    cases he : S.event with
    | none => exact (hn he).elim
    | some p =>
      obtain ⟨i, _, ht, _⟩ := native_event_hits_min S concept x hq he
      refine ⟨i, ?_⟩
      rw [ht]
      exact ENNReal.coe_le_coe.mpr
        (Real.toNNReal_le_iff_le_coe.mpr (S.attained p.1 p.2 he).2.1)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

def firstLabelBy (a : A) (H : ℝ≥0) (i : Fin (N a)) : Set Ω :=
  {ω | ((r.records H ω a false).val.val 0).2 = Sum.inl i}

/-- The uncensored label is read from the actual first record on expanding
integer windows. A run that never acts belongs to none of these events. -/
def firstLabel (a : A) (i : Fin (N a)) : Set Ω := ⋃ k : ℕ, firstLabelBy r a k i

theorem firstLabelBy_measurable (a : A) (H : ℝ≥0) (i : Fin (N a)) :
    MeasurableSet (firstLabelBy r a H i) := by
  have hf : Measurable fun h : GroupClockHistories A N ↦ ((h a false).val.val 0).2 := by
    exact measurable_snd.comp ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp (measurable_pi_apply a)))))
  exact measurableSet_eq_fun (hf.comp ((r.measurable_records H).mono (ℱ.le _) le_rfl))
    measurable_const

theorem firstLabel_measurable (a : A) (i : Fin (N a)) :
    MeasurableSet (firstLabel r a i) := MeasurableSet.iUnion fun k ↦ firstLabelBy_measurable r a k i

theorem firstLabelBy_search (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a)) :
    ω ∈ firstLabelBy r a H i ↔ ∃ t, (r.nativeSearch H ω a false 0).event = some (t, i) := by
  change ((r.records H ω a false).val.val 0).2 = Sum.inl i ↔ _
  rw [r.native_record_slot]
  cases he : (r.nativeSearch H ω a false 0).event with
  | none => simp [emptyActionSlot]
  | some p =>
    simp only [Sum.inl.injEq, Option.some.injEq]
    exact ⟨fun h ↦ ⟨p.1, Prod.ext rfl h⟩, fun ⟨_, ht⟩ ↦ congrArg Prod.snd ht⟩

theorem activity_guard_identifies {m : ℕ} (a : A) (concept : Fin (m + 1) ↪ Fin (N a))
    (hmask : ∀ k, (r.member a).reads.outputs k = true ↔ ∃ i, concept i = k)
    (hread : ∀ z, (r.member a).reads.output z = z.val.1)
    {α : ℝ} (hbar : (r.member a).reads.actionBar = α) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ), ∀ k,
      0 ≤ r.nativeGuard H ω a false t k ↔
        ∃ i, concept i = k ∧ α ≤ activity r a t.val.toNNReal ω (concept i) := by
  filter_upwards [r.physical] with ω hp t k
  have hg := A630TwoRaces.guardProcess_native r a false H ω t.property k
  rw [hg, A630TwoRaces.guardProcess]
  rw [(A630TwoRaces.guard_qualification (r.member a).reads
    (physicalRetract (r.path a t.val.toNNReal ω)) k).2, hread, hbar, hmask]
  change (∃ i, concept i = k) ∧
    α ≤ mindActivity (physicalRetract (r.path a t.val.toNNReal ω)).val k ↔ _
  rw [physicalRetract_of_physical (hp a t.val.toNNReal)]
  constructor
  · rintro ⟨⟨i, hi⟩, hx⟩
    exact ⟨i, hi, by simpa only [hi, activity] using hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨⟨i, hi⟩, by simpa only [hi, activity] using hx⟩

end
end MindFormal.A699Shared

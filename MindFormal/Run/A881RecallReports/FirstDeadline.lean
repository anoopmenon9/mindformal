import MindFormal.Tools.A881RecallReports.FirstDeadline
import MindFormal.Run.A881RecallReports.Deadline

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeFirstDeadline (a : A) (i : Fin (N a)) (H : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  ⨅ k : ℕ, appropriateSlot i s H ((E.observed.records H ω a false).val.val k)

theorem nativeFirstDeadline_measurable (a : A) (i : Fin (N a)) (H : ℝ≥0) (s : ℝ) :
    Measurable (nativeFirstDeadline E a i H s) := by
  apply Measurable.iInf
  intro k
  exact (appropriateSlot_measurable i s (H : ℝ)).comp
    ((measurable_pi_apply k).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
        ((measurable_pi_apply a).comp ((E.observed.measurable_records H).mono (ℱ.le H) le_rfl))))))

theorem nativeFirstDeadline_bounds (a : A) (i : Fin (N a)) (H : ℝ≥0) (s : ℝ)
    (hs : s ≤ H) (ω : Ω) : nativeFirstDeadline E a i H s ω ∈ Icc 0 ((H : ℝ) - s) := by
  have hb (k : ℕ) := appropriateSlot_bounds i hs ((E.observed.records H ω a false).val.val k)
  exact ⟨le_ciInf fun k ↦ (hb k).1, (ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (hb k).1⟩ 0).trans (hb 0).2⟩

theorem nativeFirstDeadline_integrable (a : A) (i : Fin (N a)) (H : ℝ≥0) (s : ℝ)
    (hs : s ≤ H) : Integrable (nativeFirstDeadline E a i H s) μ := by
  apply (integrable_const ((H : ℝ) - s)).mono'
    (nativeFirstDeadline_measurable E a i H s).aestronglyMeasurable
  exact .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (nativeFirstDeadline_bounds E a i H s hs ω).1]
    exact (nativeFirstDeadline_bounds E a i H s hs ω).2

/-- A native slot is the first appropriate report of this phase when all
earlier actual slots precede it. Later slots are ordered by the native
positive pause, rather than a supplied reporting itinerary. -/
theorem nativeFirstDeadline_event (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ)
    (s t : ℝ) (ω : Ω) (hs : s ≤ t) (ht : t ≤ H)
    (prior : ∀ j < k, ∀ u q, ((nativeClock E a H ω false).search j).event = some (u, q) → u < s)
    (he : ((nativeClock E a H ω false).search k).event = some (t, i)) :
    nativeFirstDeadline E a i H s ω = t - s := by
  have hsH : s ≤ H := hs.trans ht
  have hb (j : ℕ) := appropriateSlot_bounds i hsH ((E.observed.records H ω a false).val.val j)
  have hbd : BddBelow (Set.range fun j : ℕ ↦ appropriateSlot i s (H : ℝ)
      ((E.observed.records H ω a false).val.val j)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (hb j).1⟩
  apply le_antisymm
  · apply (ciInf_le hbd k).trans
    rw [native_clock_record, he, appropriateSlot_event i hs ht]
  · apply le_ciInf
    intro j
    rw [native_clock_record]
    cases hj : ((nativeClock E a H ω false).search j).event with
    | none =>
      simp only [appropriateSlot, emptyActionSlot, Sum.inr_ne_inl, false_and, ↓reduceIte]
      linarith
    | some p =>
      change t - s ≤ appropriateSlot i s (H : ℝ) (p.1, Sum.inl p.2)
      have ha := ((nativeClock E a H ω false).search j).attained p.1 p.2 hj
      by_cases hjk : j < k
      · have hp := prior j hjk p.1 p.2 hj
        simp only [appropriateSlot, not_le.mpr hp, and_false, ↓reduceIte]
        linarith
      · have htime : t ≤ p.1 := by
          by_cases heq : j = k
          · subst j
            have hp := Option.some.inj (he.symm.trans hj)
            exact (congrArg Prod.fst hp).le
          · have hsep := native_event_separated (nativeClock E a H ω false)
              (by omega : k < j) he hj
            linarith [(nativeClock E a H ω false).positive_pause]
        unfold appropriateSlot
        split
        · rw [slotDeadline_event p.2 (hs.trans htime) ha.2.1]
          linarith
        · linarith

theorem nativeFirstDeadline_none (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ)
    (s : ℝ) (ω : Ω)
    (prior : ∀ j < k, ∀ u q, ((nativeClock E a H ω false).search j).event = some (u, q) → u < s)
    (he : ((nativeClock E a H ω false).search k).event = none) :
    nativeFirstDeadline E a i H s ω = (H : ℝ) - s := by
  have hnone : ∀ j, k ≤ j → ((nativeClock E a H ω false).search j).event = none := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact he
    | succ j _ ih => exact (nativeClock E a H ω false).terminal j ih
  have hall (j : ℕ) : appropriateSlot i s (H : ℝ)
      ((E.observed.records H ω a false).val.val j) = (H : ℝ) - s := by
    rw [native_clock_record]
    by_cases hj : j < k
    · cases hje : ((nativeClock E a H ω false).search j).event with
      | none => simp [appropriateSlot, emptyActionSlot]
      | some p =>
        have hp := prior j hj p.1 p.2 hje
        simp [appropriateSlot, not_le.mpr hp]
    · rw [hnone j (by omega)]
      simp [appropriateSlot, emptyActionSlot]
  simp only [nativeFirstDeadline, hall, ciInf_const]

theorem nativeFirstDeadline_slot (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ)
    (s : ℝ) (ω : Ω)
    (prior : ∀ j < k, ∀ u q, ((nativeClock E a H ω false).search j).event = some (u, q) → u < s)
    (hrel : s ≤ (nativeClock E a H ω false).release k)
    (labels : ∀ t j, ((nativeClock E a H ω false).search k).event = some (t, j) → j = i) :
    nativeFirstDeadline E a i H s ω = nativeDeadline E a H k s ω := by
  cases he : ((nativeClock E a H ω false).search k).event with
  | none => rw [nativeFirstDeadline_none E a i H k s ω prior he, nativeDeadline_none E a H k s ω he]
  | some p =>
    have ha := ((nativeClock E a H ω false).search k).attained p.1 p.2 he
    have hi := labels p.1 p.2 he
    rw [nativeDeadline_event E a H k s p.1 ω p.2 (hrel.trans ha.1) ha.2.1 he]
    have he' : ((nativeClock E a H ω false).search k).event = some (p.1, i) := by
      exact he.trans (congrArg some (Prod.ext rfl hi))
    exact nativeFirstDeadline_event E a i H k s p.1 ω (hrel.trans ha.1) ha.2.1 prior he'

theorem native_action_event_label (a : A) (i : Fin (N a)) (H : ℝ≥0) (k : ℕ)
    (s : ℝ) (ω : Ω) (hs : 0 ≤ s)
    (hrel : s ≤ (nativeClock E a H ω false).release k)
    (hrivals : ∀ t ∈ Icc s H, ∀ j, j ≠ i → nativeActionGuard E a ω j t.toNNReal < 0)
    (t : ℝ) (j : Fin (N a))
    (he : ((nativeClock E a H ω false).search k).event = some (t, j)) : j = i := by
  have ha := ((nativeClock E a H ω false).search k).attained t j he
  have hts := hrel.trans ha.1
  have hg := ha.2.2
  rw [native_action_clock_guard E a H ω t ⟨hs.trans hts, ha.2.1⟩] at hg
  by_contra hji
  exact (not_lt_of_ge hg) ((min_le_left _ _).trans_lt (hrivals t ⟨hts, ha.2.1⟩ j hji))

theorem native_first_deadline_mean (aH aL : A) (iH : Fin (N aH)) (iL : Fin (N aL))
    (H : ℝ≥0) (s d ε : ℝ) (hs : s ≤ H) (hd : 0 ≤ d)
    (G : Set Ω) (hm : MeasurableSet G) (hp : 1 - ε ≤ μ.real G)
    (hg : ∀ᵐ ω ∂μ, ω ∈ G → d ≤
      nativeFirstDeadline E aL iL H s ω - nativeFirstDeadline E aH iH H s ω) :
    d * (1 - ε) - ((H : ℝ) - s) * ε ≤
      ∫ ω, nativeFirstDeadline E aL iL H s ω - nativeFirstDeadline E aH iH H s ω ∂μ := by
  apply bounded_failure_mean hm
    ((nativeFirstDeadline_integrable E aL iL H s hs).sub
      (nativeFirstDeadline_integrable E aH iH H s hs)) (by linarith)
    (.of_forall fun ω ↦ by
      have hL := nativeFirstDeadline_bounds E aL iL H s hs ω
      have hH := nativeFirstDeadline_bounds E aH iH H s hs ω
      change -((H : ℝ) - s) ≤ nativeFirstDeadline E aL iL H s ω - nativeFirstDeadline E aH iH H s ω
      linarith [hL.1, hH.2]) hg hp

end
end MindFormal.A881RecallReports

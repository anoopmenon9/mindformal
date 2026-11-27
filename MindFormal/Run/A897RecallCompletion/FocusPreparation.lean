import MindFormal.Run.A897RecallCompletion.PreparationBounds
import MindFormal.Run.CompanionAttention.NativeClock

set_option linter.style.header false
set_option linter.style.longLine false

/-! IV returns on the original clock. A release is read from that clock;
the selected event and its pulse follow from qualification and full score
inequalities. The entering release and earlier branch are retained. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_list_focus : ∀ᵐ ω ∂μ, ∀ a (H : ℝ≥0) (k : ℕ) (r : ℝ) (i : Fin (N a)),
    (nativeClock E a H ω true).release k = r →
    0 ≤ r → r ≤ H → E.observed.release a ω true ≤ r →
    (E.observed.member a).reads.awarenessBar ≤
      mindActivity (E.observed.path a r.toNNReal ω) i →
    (E.observed.member a).reads.attentionBar ≤ nativeScore E a ω i r.toNNReal →
    (∀ j, j ≠ i → nativeScore E a ω j r.toNNReal < nativeScore E a ω i r.toNNReal) →
    ((nativeClock E a H ω true).search k).event = some (r, i) ∧
      ∀ t : ℝ≥0, r ≤ t → (t : ℝ) < r + (E.observed.member a).pause true → t ≤ H →
        E.observed.pulseRemaining a ω i ≤ t → E.observed.rawMode t ω a i = 1 := by
  filter_upwards [native_guard_actual E] with ω hg a H k r i hr hr0 hrH hcarry haware hscore hwins
  let S := nativeClock E a H ω true
  have hrel : S.release k = r := hr
  have hguard : 0 ≤ residualGuard (E.observed.release a ω true)
      (fun u ↦ (E.observed.member a).reads.guards true
        ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend H.coe_nonneg u)) r i := by
    rw [native_clock_guard E a H ω r ⟨hr0, hrH⟩, hg]
    exact le_min (le_min (sub_nonneg.mpr haware) (sub_nonneg.mpr hscore))
      (sub_nonneg.mpr hcarry)
  have he : (S.search k).event = some (r, i) := by
    have hh := search_at_release (S.search k) i (by simpa only [hrel] using hrH)
      (by simpa only [hrel] using hguard) (by
        intro j hj _
        simpa only [hrel, native_clock_score E a H ω r ⟨hr0, hrH⟩] using hwins j hj)
    simpa only [hrel] using hh
  refine ⟨he, ?_⟩
  intro t hrt htp htH hrem
  rw [native_clock_pulse E a H ω i t htH hrem]
  apply ite_eq_left
  exact ⟨k, r, he, hrt, htp⟩

/-- General native returns may occur strictly after a release. Their
earlier complete guards, current qualification and strict score margin
derive the event, without prescribing a successful focus record. -/
theorem native_list_focus_at : ∀ᵐ ω ∂μ, ∀ a (H : ℝ≥0) (k : ℕ) (r : ℝ) (i : Fin (N a)),
    (nativeClock E a H ω true).release k ≤ r →
    0 ≤ r → r ≤ H → E.observed.release a ω true ≤ r →
    (∀ u ∈ Ico ((nativeClock E a H ω true).release k) r, ∀ j,
      nativeGuard E a ω j u.toNNReal < 0) →
    (E.observed.member a).reads.awarenessBar ≤
      mindActivity (E.observed.path a r.toNNReal ω) i →
    (E.observed.member a).reads.attentionBar ≤ nativeScore E a ω i r.toNNReal →
    (∀ j, j ≠ i → nativeScore E a ω j r.toNNReal < nativeScore E a ω i r.toNNReal) →
    ((nativeClock E a H ω true).search k).event = some (r, i) ∧
      ∀ t : ℝ≥0, r ≤ t → (t : ℝ) < r + (E.observed.member a).pause true → t ≤ H →
        E.observed.pulseRemaining a ω i ≤ t → E.observed.rawMode t ω a i = 1 := by
  filter_upwards [native_guard_actual E] with ω hg a H k r i hrel hr0 hrH hcarry hbefore haware hscore hwins
  let S := nativeClock E a H ω true
  have hguard : 0 ≤ residualGuard (E.observed.release a ω true)
      (fun u ↦ (E.observed.member a).reads.guards true
        ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend H.coe_nonneg u)) r i := by
    rw [native_clock_guard E a H ω r ⟨hr0, hrH⟩, hg]
    exact le_min (le_min (sub_nonneg.mpr haware) (sub_nonneg.mpr hscore))
      (sub_nonneg.mpr hcarry)
  have he : (S.search k).event = some (r, i) := by
    apply (native_event_iff (S.search k) i).mpr
    refine ⟨hrel, hrH, hguard, ?_, ?_, ?_⟩
    · intro u hu hur j
      by_cases hu0 : 0 ≤ u
      · rw [native_clock_guard E a H ω u ⟨hu0, hur.le.trans hrH⟩]
        exact (min_le_left _ _).trans_lt (hbefore u ⟨hu, hur⟩ j)
      · change min _ (u - (E.observed.release a ω true : ℝ)) < 0
        exact (min_le_right _ _).trans_lt (sub_neg.mpr
          ((lt_of_not_ge hu0).trans_le (E.observed.release a ω true).coe_nonneg))
    · intro j _
      rw [native_clock_score E a H ω r ⟨hr0, hrH⟩,
        native_clock_score E a H ω r ⟨hr0, hrH⟩]
      by_cases hj : j = i
      · subst j; exact le_rfl
      · exact (hwins j hj).le
    · intro j _ heq
      rw [native_clock_score E a H ω r ⟨hr0, hrH⟩,
        native_clock_score E a H ω r ⟨hr0, hrH⟩] at heq
      by_cases hj : j = i
      · subst j; exact le_rfl
      · exact False.elim ((ne_of_lt (hwins j hj)) heq)
  refine ⟨he, ?_⟩
  intro t hrt htp htH hrem
  rw [native_clock_pulse E a H ω i t htH hrem]
  apply ite_eq_left
  exact ⟨k, r, he, hrt, htp⟩

/-- Physical checks at a permitted return, rather than a supplied IV
event. Half-open pulse coverage is explicit, including an inherited pulse's
expiry. The closed comparison endpoint still needs separate treatment when
the phase length equals the IV pause. -/
structure FocusReturnPreparation (a : A) (H : ℝ≥0) (ω : Ω)
    (i : Fin (N a)) (t : ℝ≥0) where
  slot : ℕ
  atTime : ℝ
  released : (nativeClock E a H ω true).release slot ≤ atTime
  nonnegative : 0 ≤ atTime
  within : atTime ≤ H
  carried : E.observed.release a ω true ≤ atTime
  earlier : ∀ u ∈ Ico ((nativeClock E a H ω true).release slot) atTime, ∀ j,
    nativeGuard E a ω j u.toNNReal < 0
  aware : (E.observed.member a).reads.awarenessBar ≤
    mindActivity (E.observed.path a atTime.toNNReal ω) i
  qualified : (E.observed.member a).reads.attentionBar ≤
    nativeScore E a ω i atTime.toNNReal
  wins : ∀ j, j ≠ i → nativeScore E a ω j atTime.toNNReal <
    nativeScore E a ω i atTime.toNNReal
  begins : atTime ≤ t
  live : (t : ℝ) < atTime + (E.observed.member a).pause true
  horizon : t ≤ H
  old_pulse_expired : E.observed.pulseRemaining a ω i ≤ t

theorem native_prepared_focus : ∀ᵐ ω ∂μ, ∀ a H i t,
    ∀ C : FocusReturnPreparation E a H ω i t,
      ((nativeClock E a H ω true).search C.slot).event = some (C.atTime, i) ∧
        E.observed.rawMode t ω a i = 1 := by
  filter_upwards [native_list_focus_at E] with ω hf a H i t C
  have hh := hf a H C.slot C.atTime i C.released C.nonnegative C.within
    C.carried C.earlier C.aware C.qualified C.wins
  exact ⟨hh.1, hh.2 t C.begins C.live C.horizon C.old_pulse_expired⟩

/-- An unfinished original pulse also supplies attention, without a new
selection or erasure of its entering debt. -/
theorem native_carried_focus (a : A) (i : Fin (N a)) (ω : Ω) (t : ℝ≥0)
    (hlive : (t : ℝ) < E.observed.pulseRemaining a ω i) :
    E.observed.rawMode t ω a i = 1 := by
  rw [congrFun (GivenCompleteHistory.focus_identity E.observed a ω (le_refl t)) i]
  unfold residualPulse
  rw [ite_eq_left hlive]
  rcases historyPulse_binary ((E.observed.member a).pause true)
      (E.observed.records t ω a true).val t i with h | h
  · rw [h]; norm_num
  · rw [Set.mem_singleton_iff] at h
    rw [h]; norm_num

def FocusCoverage (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a)) (t : ℝ≥0) : Prop :=
  (t : ℝ) < E.observed.pulseRemaining a ω i ∨
    Nonempty (FocusReturnPreparation E a H ω i t)

theorem native_prepared_focus_coverage : ∀ᵐ ω ∂μ, ∀ a H i t,
    FocusCoverage E a H ω i t → E.observed.rawMode t ω a i = 1 := by
  filter_upwards [native_prepared_focus E] with ω hf a H i t C
  rcases C with h | h
  · exact native_carried_focus E a i ω t h
  · exact (hf a H i t (Classical.choice h)).2

end
end MindFormal.A897RecallCompletion

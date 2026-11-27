import MindFormal.Run.A678NativeEncounter.Events

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeEncounter
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeSelectedBeforeDone (H : ℝ≥0) (a : A) (done card : Fin (N a)) : Set Ω :=
  {ω | ∃ k t, (E.observed.records H ω a false).val.val k = (t, Sum.inl card) ∧
    ∀ j, j < k → ∀ s,
      (E.observed.records H ω a false).val.val j ≠ (s, Sum.inl done)}

/-- The first free native race selects a mentioned port under its own full
response certificate. The winning mentioned port need not be prescribed. -/
theorem mentioned_first (H : ℝ≥0) (ω : Ω) (a : A) (k : ℕ)
    (mentioned : Set (Fin (N a))) {h : ℝ}
    (released : E.observed.nativeRelease H ω a false k ≤ h) (deadline : h ≤ H)
    (ready : ∃ j ∈ mentioned, 0 ≤ E.observed.nativeGuard H ω a false h j)
    (quiet : ∀ t ∈ Icc (E.observed.nativeRelease H ω a false k) h,
      ∀ j, j ∉ mentioned → E.observed.nativeGuard H ω a false t j < 0) :
    ∃ t ≤ h, ∃ j ∈ mentioned,
      (E.observed.records H ω a false).val.val k = (t, Sum.inl j) := by
  let S := E.observed.nativeSearch H ω a false k
  obtain ⟨j, hj, hready⟩ := ready
  cases he : S.event with
  | none =>
    exact False.elim ((not_lt_of_ge hready) (S.deferred he h ⟨released, deadline⟩ j))
  | some p =>
    have hp := S.attained p.1 p.2 he
    have ht : p.1 ≤ h := by
      by_contra hn
      exact (not_lt_of_ge hready) (S.earliest p.1 p.2 he h released (lt_of_not_ge hn) j)
    have hm : p.2 ∈ mentioned := by
      by_contra hn
      exact (not_lt_of_ge hp.2.2) (quiet p.1 ⟨hp.1, ht⟩ p.2 hn)
    exact ⟨p.1, ht, p.2, hm, by rw [E.observed.native_record_slot]; exact he ▸ rfl⟩

/-- A completed, literally recorded prefix ending in `done` excludes every
unmentioned card before completion. This charges the terminating race too. -/
theorem completed_word_excludes (H : ℝ≥0) (ω : Ω) (a : A)
    (count : ℕ) (label : ℕ → Fin (N a)) (L U : ℕ → ℝ)
    (done card : Fin (N a)) (hc : 0 < count) (last_done : label (count - 1) = done)
    (no_card : ∀ k, k < count → label k ≠ card)
    (word : ∀ k, k < count → ∃ t ∈ Icc (L k) (U k),
      (E.observed.records H ω a false).val.val k = (t, Sum.inl (label k))) :
    ω ∉ nativeSelectedBeforeDone E H a done card := by
  rintro ⟨k, t, he, hbefore⟩
  by_cases hk : k < count
  · obtain ⟨s, _, hs⟩ := word k hk
    have hl : label k = card := Sum.inl.inj (congrArg Prod.snd (hs.symm.trans he))
    exact no_card k hk hl
  · obtain ⟨s, _, hs⟩ := word (count-1) (by omega)
    exact hbefore (count-1) (by omega) s (last_done ▸ hs)

/-- The full-state enclosure and every actual release imply the complete
selected-set exclusion, rather than just the first selected card. -/
theorem response_certificate {H : ℝ≥0}
    (F : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (ω : Ω) (a : A) {count : ℕ} {error : ℝ}
    (M : EventMargins E F ω a false count error)
    (tube : ∀ t : HorizonTime H, ‖groupPath E H ω t - F.path ω t‖ ≤ error)
    (done card : Fin (N a)) (hc : 0 < count) (last_done : M.label (count-1) = done)
    (no_card : ∀ k, k < count → M.label k ≠ card) :
    (∀ k, k < count → ∃ t ∈ Icc (M.L k) (M.U k),
      (E.observed.records H ω a false).val.val k = (t, Sum.inl (M.label k)) ∧
      E.observed.nativeRelease H ω a false (k+1) =
        t+(E.observed.member a).pause false) ∧
      ω ∉ nativeSelectedBeforeDone E H a done card := by
  have hr := M.native_labels E F tube
  exact ⟨hr, completed_word_excludes E H ω a count M.label M.L M.U done card hc
    last_done no_card (fun k hk ↦ by
      obtain ⟨t, ht, he, _⟩ := hr k hk
      exact ⟨t, ht, he⟩)⟩

/-- A negative candidate's full output margin excludes its every actual
act. Its awareness margin is a different certificate. -/
theorem quiet_response {H : ℝ≥0}
    (F : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (ω : Ω) (a : A) (candidate : Fin (N a)) {error scoreError : ℝ}
    (tube : ∀ t : HorizonTime H, ‖groupPath E H ω t - F.path ω t‖ ≤ error)
    (bound : ∀ t ∈ Icc 0 (H : ℝ), ∀ s,
      ‖s-referenceMember F ω a t‖ ≤ error →
      |(E.observed.member a).reads.guards false (physicalRetract s) candidate-
        referenceGuard E F ω a false t candidate| ≤ scoreError)
    (quiet : ∀ t ∈ Icc 0 (H : ℝ),
      referenceGuard E F ω a false t candidate < -scoreError) :
    ∀ k, ((E.observed.records H ω a false).val.val k).2 ≠ Sum.inl candidate := by
  apply E.observed.native_label_absent
  intro t ht
  have hm : ‖E.observed.path a t.toNNReal ω-referenceMember F ω a t‖ ≤ error := by
    have hnn : t.toNNReal = (⟨t, ht.1⟩ : ℝ≥0) := by
      ext
      exact Real.coe_toNNReal t ht.1
    have hre : referenceMember F ω a t = fun i ↦ F.path ω ⟨t, ht⟩ ⟨a, i⟩ := by
      unfold referenceMember
      rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
    rw [hnn, hre]
    apply (pi_norm_le_iff_of_nonneg
      ((norm_nonneg _).trans (tube ⟨0, le_rfl, H.coe_nonneg⟩))).mpr
    intro i
    exact (norm_le_pi_norm (groupPath E H ω ⟨t, ht⟩-F.path ω ⟨t, ht⟩)
      ⟨a, i⟩).trans (tube ⟨t, ht⟩)
  rw [guard_at E H ω a false ht]
  have hb := abs_le.mp (bound t ht _ hm)
  linarith [quiet t ht]

end
end MindFormal.A695LogicPaper

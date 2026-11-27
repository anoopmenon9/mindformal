import MindFormal.Run.CountableContinuationRepair.Conditions
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {C : CorridorControl E a H} {ω : Ω}

namespace CorridorControl

def referenceGuard (C : CorridorControl E a H) (ω : Ω) (c : Bool) (t : ℝ) :=
  (E.observed.member a).reads.guards c (physicalRetract (C.reference.path ω t.toNNReal))

def referenceScore (C : CorridorControl E a H) (ω : Ω) (c : Bool) (t : ℝ) :=
  (E.observed.member a).reads.scores c (physicalRetract (C.reference.path ω t.toNNReal))

theorem native_guard_at (c : Bool) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    E.observed.nativeGuard H ω a c t =
      (E.observed.member a).reads.guards c (physicalRetract (E.observed.path a t.toNNReal ω)) := by
  unfold ObservedContinuation.nativeGuard
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  rfl

theorem native_score_at (c : Bool) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    E.observed.nativeScore H ω a c t =
      (E.observed.member a).reads.scores c (physicalRetract (E.observed.path a t.toNNReal ω)) := by
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  rfl

/-- Local read Lipschitz bounds are imposed on the full state box, before
any successful path or record has been derived. -/
structure ReadBounds (C : CorridorControl E a H) (ω : Ω) (c : Bool) where
  guardL : Fin (N a) → ℝ
  scoreL : Fin (N a) → ℝ
  guard_nonneg : ∀ i, 0 ≤ guardL i
  score_nonneg : ∀ i, 0 ≤ scoreL i
  guard : ∀ t ∈ Icc 0 (H : ℝ), ∀ s, ‖s - C.reference.path ω t.toNNReal‖ ≤ C.radius → ∀ i,
    |(E.observed.member a).reads.guards c (physicalRetract s) i - C.referenceGuard ω c t i| ≤
      guardL i * ‖s - C.reference.path ω t.toNNReal‖
  score : ∀ t ∈ Icc 0 (H : ℝ), ∀ s, ‖s - C.reference.path ω t.toNNReal‖ ≤ C.radius → ∀ i,
    |(E.observed.member a).reads.scores c (physicalRetract s) i - C.referenceScore ω c t i| ≤
      scoreL i * ‖s - C.reference.path ω t.toNNReal‖

theorem Tube.guard (h : C.Tube ω) (c : Bool) (R : C.ReadBounds ω c)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    |E.observed.nativeGuard H ω a c t i - C.referenceGuard ω c t i| ≤ R.guardL i * C.error := by
  rw [native_guard_at c ht]
  exact h.read _ (Real.toNNReal_le_iff_le_coe.mpr ht.2) (R.guard_nonneg i)
    (fun s hs ↦ R.guard t ht s hs i)

theorem Tube.score (h : C.Tube ω) (c : Bool) (R : C.ReadBounds ω c)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    |E.observed.nativeScore H ω a c t i - C.referenceScore ω c t i| ≤ R.scoreL i * C.error := by
  rw [native_score_at c ht]
  exact h.read _ (Real.toNNReal_le_iff_le_coe.mpr ht.2) (R.score_nonneg i)
    (fun s hs ↦ R.score t ht s hs i)

/-- Reference margins derive the actual native hit, on either clock and
any slot. The entering and preceding releases are the literal carried ones. -/
theorem Tube.native_mark (h : C.Tube ω) (c : Bool) (R : C.ReadBounds ω c)
    (k : ℕ) (w : Fin (N a)) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ H)
    (release : E.observed.nativeRelease H ω a c k ≤ u)
    (before : ∀ t, E.observed.nativeRelease H ω a c k ≤ t → t < l → ∀ i,
      C.referenceGuard ω c t i < -R.guardL i * C.error)
    (atEnd : R.guardL w * C.error ≤ C.referenceGuard ω c u w)
    (rivals : ∀ t ∈ Icc l u, ∀ j, j ≠ w →
      -R.guardL j * C.error ≤ C.referenceGuard ω c t j →
      R.guardL w * C.error ≤ C.referenceGuard ω c t w ∧
        (R.scoreL j + R.scoreL w) * C.error <
          C.referenceScore ω c t w - C.referenceScore ω c t j) :
    ∃ t ∈ Icc l u, (E.observed.records H ω a c).val.val k = (t, Sum.inl w) := by
  apply ObservedContinuation.RaceMargin.native_mark
  refine ⟨release, hu, ?_, ?_, ?_⟩
  · intro t ht htl i
    have ht0 : 0 ≤ t := (E.observed.release a ω c).coe_nonneg.trans
      ((le_max_right _ _).trans ht)
    have hb := (abs_le.mp (h.guard c R ⟨ht0, htl.le.trans (hlu.trans hu)⟩ i)).2
    linarith [before t ht htl i]
  · have hb := (abs_le.mp (h.guard c R ⟨hl.trans hlu, hu⟩ w)).1
    linarith
  · intro t ht j hj hjg
    have htH : t ∈ Icc 0 (H : ℝ) := ⟨hl.trans ht.1, ht.2.trans hu⟩
    have hgj := abs_le.mp (h.guard c R htH j)
    have hr := rivals t ht j hj (by linarith [hgj.2])
    have hgw := abs_le.mp (h.guard c R htH w)
    have hsj := abs_le.mp (h.score c R htH j)
    have hsw := abs_le.mp (h.score c R htH w)
    constructor
    · linarith [hr.1, hgw.1]
    · nlinarith [hr.2, hsj.2, hsw.1]

theorem Tube.native_defers (h : C.Tube ω) (c : Bool) (R : C.ReadBounds ω c) (k : ℕ)
    (quiet : ∀ t ∈ Icc (E.observed.nativeRelease H ω a c k) (H : ℝ), ∀ i,
      C.referenceGuard ω c t i < -R.guardL i * C.error) :
    (E.observed.records H ω a c).val.val k = emptyActionSlot (Fin (N a)) := by
  apply E.observed.native_defers
  intro t ht i
  have ht0 := (E.observed.release a ω c).coe_nonneg.trans ((le_max_right _ _).trans ht.1)
  have hb := (abs_le.mp (h.guard c R ⟨ht0, ht.2⟩ i)).2
  linarith [quiet t ht i]

theorem Tube.native_absent (h : C.Tube ω) (c : Bool) (R : C.ReadBounds ω c) (w : Fin (N a))
    (quiet : ∀ t ∈ Icc 0 (H : ℝ), C.referenceGuard ω c t w < -R.guardL w * C.error) :
    ∀ k, ((E.observed.records H ω a c).val.val k).2 ≠ Sum.inl w := by
  apply E.observed.native_label_absent
  intro t ht
  have hb := (abs_le.mp (h.guard c R ht w)).2
  linarith [quiet t ht]

theorem Tube.writer (h : C.Tube ω) (hω : ω ∈ C.enclosure) (t : HorizonTime H) :
    ‖nativeWriter E a ω t - C.reference.writer ω t‖ ≤ C.L * C.error + C.forcing ω t :=
  (C.writer ω hω t ((h.norm _ t.property.2).trans C.close.le)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h.norm _ t.property.2) C.L_nonneg) (le_refl _))

end CorridorControl
end
end MindFormal.CountableContinuationRepair

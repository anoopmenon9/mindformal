import MindFormal.Chapters.Ch02.A630NativeMargins.Counts
import MindFormal.Chapters.Ch02.A630NativeMargins.Arrivals

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The reads of 02.20's RP13–RP16 on the corridor of the complete native
experiment: the printed infimum counts, a first search whose action rivals
are the outputs only, the shifted-level arrival facts of one read, and the
constant-target reference of RP16. -/

namespace MindFormal.A777ReferencePath
noncomputable section
open Set MeasureTheory GroupsWorld A630NativeMargins A678NativeEncounter
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- RP13's count: the items whose infimum over the time set is at least the level. -/
def infCount {I T : Type*} (items : Finset I) (times : Set T) (x : T → I → ℝ) (level : ℝ) : ℕ :=
  (items.filter fun i ↦ level ≤ sInf ((fun t ↦ x t i) '' times)).card

theorem infCount_eq {I T : Type*} (items : Finset I) (times : Set T) (x : T → I → ℝ)
    (level : ℝ) (nonempty : times.Nonempty)
    (bounded : ∀ i, BddBelow ((fun t ↦ x t i) '' times)) :
    infCount items times x level = intervalCount items times x level := by
  unfold infCount intervalCount
  congr 1
  exact Finset.filter_congr fun i _ ↦
    interval_inf_iff times (fun t ↦ x t i) level nonempty (bounded i)

theorem path_bddBelow {H : ℝ≥0} {K : Type*} (p : C(HorizonTime H, K → ℝ)) (c : K)
    (S : Set (HorizonTime H)) : BddBelow ((fun t ↦ p t c) '' S) :=
  (isCompact_range ((continuous_apply c).comp p.continuous)).bddBelow.mono
    (image_subset_range _ _)

/-- RP15's conclusions for one read against its reference with uniform error
`err` on `[0,H]`: the shifted-level bracket of the censored first hit, the
infinite value of an empty hitting set, and the time error at a crossing of
positive slope under its printed neighbourhood and no-earlier-hit conditions. -/
structure ArrivalBracket (H err : ℝ) (actual reference : ℝ → ℝ) : Prop where
  bracket : ∀ θ : ℝ,
    firstHit H (fun t ↦ θ - err ≤ reference t) ≤ firstHit H (fun t ↦ θ ≤ actual t) ∧
      firstHit H (fun t ↦ θ ≤ actual t) ≤ firstHit H (fun t ↦ θ + err ≤ reference t)
  deferral : ∀ θ : ℝ, (¬ ∃ t ∈ Icc 0 H, θ ≤ actual t) →
    firstHit H (fun t ↦ θ ≤ actual t) = ⊤
  slope : ∀ θ m tref : ℝ, 0 < m → 0 ≤ tref - err / m ∧ tref + err / m ≤ H →
    ContinuousOn reference (Icc (tref - err / m) (tref + err / m)) →
    DifferentiableOn ℝ reference (interior (Icc (tref - err / m) (tref + err / m))) →
    (∀ t ∈ interior (Icc (tref - err / m) (tref + err / m)), m ≤ deriv reference t) →
    reference tref = θ →
    (∀ t ∈ Icc 0 H, t < tref - err / m → reference t < θ - err) →
    ∃ t ∈ Icc (tref - err / m) (tref + err / m),
      firstHit H (fun s ↦ θ ≤ actual s) = (t : WithTop ℝ) ∧ |t - tref| ≤ err / m

theorem arrivalBracket {H err : ℝ} {actual reference : ℝ → ℝ} (herr : 0 ≤ err)
    (distance : ∀ t ∈ Icc 0 H, |actual t - reference t| ≤ err) :
    ArrivalBracket H err actual reference where
  bracket θ := (result_02_20_5_censored_L636 (θ := θ) herr distance).1
  deferral θ := (result_02_20_5_censored_L636 (θ := θ) herr distance).2.2.2.2
  slope _ _ _ hm hi hc hd hs hx he :=
    result_02_20_5_slope_L636 herr hm hi hc hd hs hx he distance

theorem firstHit_congr {H : ℝ} {P Q : ℝ → Prop} (h : ∀ t ∈ Icc 0 H, P t ↔ Q t) :
    firstHit H P = firstHit H Q :=
  le_antisymm (firstHit_mono fun t ht hq ↦ (h t ht).mpr hq)
    (firstHit_mono fun t ht hp ↦ (h t ht).mp hp)

/-- RP1's reference with a constant evaluated target is I's held-target curve. -/
theorem expConv_constant_target {ν : ℝ} (hν : 0 < ν) (x₀ target t : ℝ) :
    expConv ν x₀ (fun _ ↦ target) t = referenceActivity ν target x₀ t := by
  rw [expConv_eq, intervalIntegral.integral_mul_const, ← mul_assoc, expKernel_integral hν,
    referenceActivity]
  ring

/-- RP16's three times as the printed logarithms. -/
theorem passage_logs (ν target start θ err : ℝ) :
    passageTime ν target start (θ - err) =
        Real.log ((target - start) / (target - θ + err)) / ν ∧
      passageTime ν target start θ = Real.log ((target - start) / (target - θ)) / ν ∧
      passageTime ν target start (θ + err) =
        Real.log ((target - start) / (target - θ - err)) / ν := by
  unfold passageTime
  refine ⟨?_, rfl, ?_⟩ <;> congr 3 <;> ring

/-- RP16's loss: when the error reaches the remaining target-to-threshold gap the
reference never reaches the upper shifted level, which then has infinite time. -/
theorem upper_unreachable {H ν target start θ err : ℝ} (hs : start < target)
    (hgap : target ≤ θ + err) :
    firstHit H (fun t ↦ θ + err ≤ referenceActivity ν target start t) = ⊤ := by
  refine ite_eq_right ?_
  rintro ⟨t, -, ht⟩
  have hm := mul_neg_of_neg_of_pos (sub_neg.mpr hs) (Real.exp_pos (-ν * t))
  unfold referenceActivity at ht
  linarith

/-- RP15's necessity of the crossing conditions: at a plateau on the threshold
(which is also an unreachable upper shifted level) a read within any positive
uniform error of a reference that hits at zero need never hit at all. -/
theorem plateau_witness {H : ℝ} (hH : 0 ≤ H) (θ : ℝ) {err : ℝ} (herr : 0 < err) :
    ∃ actual reference : ℝ → ℝ, Continuous actual ∧ Continuous reference ∧
      (∀ t ∈ Icc 0 H, |actual t - reference t| ≤ err) ∧
      firstHit H (fun t ↦ θ ≤ reference t) = ((0 : ℝ) : WithTop ℝ) ∧
      firstHit H (fun t ↦ θ ≤ actual t) = ⊤ := by
  refine ⟨fun _ ↦ θ - err, fun _ ↦ θ, continuous_const, continuous_const, ?_, ?_, ?_⟩
  · intro t _
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos herr]
  · rw [firstHit, ite_eq_left ⟨0, ⟨le_rfl, hH⟩, le_rfl⟩]
    congr 1
    apply le_antisymm
    · exact csInf_le ⟨0, fun t ht ↦ ht.1.1⟩ ⟨⟨le_rfl, hH⟩, le_rfl⟩
    · exact le_csInf ⟨0, ⟨le_rfl, hH⟩, le_rfl⟩ fun t ht ↦ ht.1.1
  · refine ite_eq_right ?_
    rintro ⟨t, -, ht⟩
    linarith

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- RP14 on the actual native IV or V search with release window `[L,U]`.
Focus rivals are all other contents; action rivals are the other outputs, since
a content that is not an output has the constant unqualified action guard. -/
theorem first_label_outputs (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ) (winner : Fin (N a)) {L U err : ℝ}
    (reference : ℝ → Fin (N a) → ℝ) (hLU : L ≤ U) (hH : U ≤ H)
    (release : r.nativeRelease H ω a c k ∈ Icc L U)
    (distance : ∀ t ∈ Icc L U, ∀ i, |r.nativeGuard H ω a c t i - reference t i| ≤ err)
    (qualifies : err < reference U winner)
    (rivals : ∀ t ∈ Icc L U, ∀ j, j ≠ winner →
      (c = true ∨ (r.member a).reads.outputs j = true) → reference t j < -err) :
    ∃ t ∈ Icc (r.nativeRelease H ω a c k) U,
      (r.records H ω a c).val.val k = (t, Sum.inl winner) := by
  apply ObservedContinuation.RaceMargin.native_mark
  refine ⟨release.2, hH, ?_, ?_, ?_⟩
  · intro t ht hlt
    exact (not_lt_of_ge ht hlt).elim
  · have h := (abs_le.mp (distance U ⟨hLU, le_rfl⟩ winner)).1
    linarith
  · intro t ht j hj hq
    by_cases hm : c = true ∨ (r.member a).reads.outputs j = true
    · have ht' : t ∈ Icc L U := ⟨release.1.trans ht.1, ht.2⟩
      have he := (abs_le.mp (distance t ht' j)).2
      have hr := rivals t ht' j hj hm
      linarith
    · simp only [not_or, Bool.not_eq_true] at hm
      obtain ⟨rfl, ho⟩ := hm
      have hg : r.nativeGuard H ω a false t j = -1 := by
        simp [ObservedContinuation.nativeGuard, PhysicalNativeReads.guards, ho]
      linarith

variable [Finite J] [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {H : ℝ≥0}

/-- An activity coordinate of the actual run on the horizon, read at a real time. -/
def actualActivity (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (ω : Ω) (i : Item (N := N)) (t : ℝ) : ℝ :=
  (groupPath E H ω).IccExtend H.coe_nonneg t ⟨i.1, .inr (.inl i.2)⟩

/-- The same activity coordinate of the corridor's checked reference. -/
def referenceActivityRead (C : CorridorBudget E H) (ω : Ω) (i : Item (N := N)) (t : ℝ) : ℝ :=
  (C.reference.path ω).IccExtend H.coe_nonneg t ⟨i.1, .inr (.inl i.2)⟩

theorem activity_distance (C : CorridorBudget E H) {ω : Ω} (hω : ω ∈ C.good)
    (i : Item (N := N)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    |actualActivity E H ω i t - referenceActivityRead C ω i t| ≤ C.error := by
  simp only [actualActivity, referenceActivityRead, ContinuousMap.coe_IccExtend,
    Set.IccExtend_of_mem _ _ ht]
  exact (C.good_close hω).1 ⟨t, ht⟩ i

end
end MindFormal.A777ReferencePath

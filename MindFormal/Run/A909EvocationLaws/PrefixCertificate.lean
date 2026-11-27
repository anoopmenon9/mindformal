import MindFormal.Run.A909EvocationLaws.ChoiceAct
set_option linter.style.header false
set_option linter.style.longLine false

/-! The joint output-sequence certificate of the first `K` choices. One
complete-learning corridor from the entering state, with reference read
margins on successive windows, derives the first `K` native acts as the
declared reference ensemble's labels on one event of mass at least one minus
its failure; the stopped error count of the first `K` choices then differs in
expectation from the reference ensemble's by at most `K` times that failure. -/

namespace MindFormal.A909EvocationLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration Filter
open CountableContinuationRepair A897NativeProbability A881NativeLaw CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)

/-- The declared reference ensemble's stopped error count over its first
`K` choices, with the same criterion and no reset. -/
def referencePrefix (answer reference : Ω → ℕ → Fin (N a)) (K : ℕ) : Ω → ℝ :=
  emittedWrongPrefix (fun k ↦ {ω | reference ω k = answer ω k})
    (fun k ↦ {ω | reference ω k ≠ answer ω k}) 32 K

/-- The actual stopped error count over the first `K` choices. -/
def actualPrefix (answer : Ω → ℕ → Fin (N a)) (K : ℕ) : Ω → ℝ :=
  emittedWrongPrefix (correct E.observed a answer) (wrong E.observed a answer) 32 K

/-- The joint output-sequence certificate: one complete-learning corridor
from the entering state, and reference read margins on successive windows
whose refractory spacing is the actual pause. -/
structure PrefixCertificate (reference : Ω → ℕ → Fin (N a)) (K : ℕ) where
  H : ℝ≥0
  corridor : CorridorControl E a H
  reads : ∀ ω, corridor.ReadBounds ω false
  lower : Ω → ℕ → ℝ
  upper : Ω → ℕ → ℝ
  lower_nonneg : ∀ ω k, k < K → 0 ≤ lower ω k
  lower_upper : ∀ ω k, k < K → lower ω k ≤ upper ω k
  upper_le : ∀ ω k, k < K → upper ω k ≤ H
  entering : ∀ ω, 0 < K → ((E.observed.release a ω false : ℝ≥0) : ℝ) ≤ upper ω 0
  next : ∀ ω k, k + 1 < K →
    upper ω k + (E.observed.member a).pause false ≤ upper ω (k + 1)
  quiet : ∀ ω k, k < K → ∀ t,
    (if k = 0 then ((E.observed.release a ω false : ℝ≥0) : ℝ)
      else lower ω (k - 1) + (E.observed.member a).pause false) ≤ t → t < lower ω k →
    ∀ i, corridor.referenceGuard ω false t i < -(reads ω).guardL i * corridor.error
  atEnd : ∀ ω k, k < K →
    (reads ω).guardL (reference ω k) * corridor.error ≤
      corridor.referenceGuard ω false (upper ω k) (reference ω k)
  rivals : ∀ ω k, k < K → ∀ t ∈ Icc (lower ω k) (upper ω k), ∀ j, j ≠ reference ω k →
    -(reads ω).guardL j * corridor.error ≤ corridor.referenceGuard ω false t j →
    (reads ω).guardL (reference ω k) * corridor.error ≤
        corridor.referenceGuard ω false t (reference ω k) ∧
      ((reads ω).scoreL j + (reads ω).scoreL (reference ω k)) * corridor.error <
        corridor.referenceScore ω false t (reference ω k) -
          corridor.referenceScore ω false t j

namespace PrefixCertificate
variable {E a} {reference : Ω → ℕ → Fin (N a)} {K : ℕ}

omit [Fintype J] in
/-- The first `K` native acts are the reference ensemble's labels, each in
its window, on the corridor's tube. -/
theorem acts (P : PrefixCertificate E a reference K) {ω : Ω} (h : P.corridor.Tube ω) :
    ∀ k < K, ∃ t ∈ Icc (P.lower ω k) (P.upper ω k),
      (E.observed.records P.H ω a false).val.val k = (t, Sum.inl (reference ω k)) := by
  intro k
  induction k with
  | zero =>
    intro hK
    refine h.native_mark false (P.reads ω) 0 (reference ω 0) (P.lower_nonneg ω 0 hK)
      (P.lower_upper ω 0 hK) (P.upper_le ω 0 hK) ?_ ?_ (P.atEnd ω 0 hK)
      (P.rivals ω 0 hK)
    · unfold ObservedContinuation.nativeRelease
      rw [(E.observed.nativeSchedule P.H ω a false).initial_release]
      exact max_le ((P.lower_nonneg ω 0 hK).trans (P.lower_upper ω 0 hK)) (P.entering ω hK)
    · intro t ht htl i
      refine P.quiet ω 0 hK t ?_ htl i
      simp only [↓reduceIte]
      exact (le_max_right _ _).trans ht
  | succ k ih =>
    intro hK
    obtain ⟨tk, htk, hslot⟩ := ih (Nat.lt_of_succ_lt hK)
    have hrec := E.observed.native_record_slot P.H ω a false k
    have hev : ((E.observed.nativeSchedule P.H ω a false).search k).event =
        (E.observed.nativeSearch P.H ω a false k).event := rfl
    cases he : (E.observed.nativeSearch P.H ω a false k).event with
    | none =>
      rw [he, hslot] at hrec
      simp [emptyActionSlot] at hrec
    | some p =>
      rw [he, hslot] at hrec
      rw [he] at hev
      have hp : p = (tk, reference ω k) := by
        obtain ⟨h1, h2⟩ := Prod.mk.inj hrec
        exact Prod.ext h1.symm (Sum.inl.inj h2).symm
      subst hp
      have hnext := (E.observed.nativeSchedule P.H ω a false).next_release k tk
        (reference ω k) hev
      have hup0 : ∀ j, j < K → P.upper ω 0 ≤ P.upper ω j := by
        intro j hj
        induction j with
        | zero => exact le_rfl
        | succ j ihj =>
          exact (ihj (Nat.lt_of_succ_lt hj)).trans (le_trans (le_add_of_nonneg_right
            (E.observed.pause_positive a false).le) (P.next ω j hj))
      refine h.native_mark false (P.reads ω) (k + 1) (reference ω (k + 1))
        (P.lower_nonneg ω _ hK) (P.lower_upper ω _ hK) (P.upper_le ω _ hK) ?_ ?_
        (P.atEnd ω _ hK) (P.rivals ω _ hK)
      · unfold ObservedContinuation.nativeRelease
        rw [hnext]
        refine max_le ?_ ((P.entering ω (Nat.zero_lt_of_lt hK)).trans (hup0 _ hK))
        linarith [htk.2, P.next ω k hK]
      · intro t ht htl i
        refine P.quiet ω (k + 1) hK t ?_ htl i
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        unfold ObservedContinuation.nativeRelease at ht
        rw [hnext] at ht
        linarith [htk.1, le_max_left (tk + (E.observed.member a).pause false)
          ((E.observed.release a ω false : ℝ≥0) : ℝ)]

omit [Fintype J] in
/-- On the tube, every one of the first `K` actual choices is correct or
wrong exactly as the reference ensemble's label is. -/
theorem agree (P : PrefixCertificate E a reference K) (answer : Ω → ℕ → Fin (N a)) {ω : Ω}
    (h : P.corridor.Tube ω) : actualPrefix E a answer K ω = referencePrefix a answer reference K ω := by
  have hlab : ∀ k < K, ∀ (lab : Ω → ℕ → Fin (N a)),
      (ω ∈ correct E.observed a lab k ↔ reference ω k = lab ω k) := by
    intro k hk lab
    obtain ⟨t, -, hslot⟩ := P.acts h k hk
    have hfull : SlotFull (horizonSlot E.observed P.H a false k ω) := by
      unfold horizonSlot; rw [hslot]; simp [SlotFull]
    constructor
    · intro hc
      obtain ⟨H', hH'⟩ := mem_iUnion.mp hc
      change (horizonSlot E.observed H' a false k ω).2 = Sum.inl (lab ω k) at hH'
      have hf' : SlotFull (horizonSlot E.observed H' a false k ω) := by
        intro hx; rw [hH'] at hx; cases hx
      have hu := slot_unique E.observed a false k ω hfull hf'
      rw [← hu] at hH'
      unfold horizonSlot at hH'
      rw [hslot] at hH'
      exact Sum.inl.inj hH'
    · intro hr
      have hle : P.H ≤ (⌈(P.H : ℝ)⌉₊ : ℝ≥0) := by
        rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact Nat.le_ceil _
      refine mem_iUnion.mpr ⟨⌈(P.H : ℝ)⌉₊, ?_⟩
      change (horizonSlot E.observed (⌈(P.H : ℝ)⌉₊ : ℕ) a false k ω).2 = Sum.inl (lab ω k)
      have := (slot_later E.observed a hle false k ω hfull).1
      rw [← this]
      unfold horizonSlot
      rw [hslot, hr]
  have hw : ∀ k < K, (ω ∈ wrong E.observed a answer k ↔ reference ω k ≠ answer ω k) := by
    intro k hk
    constructor
    · rintro hwr
      obtain ⟨i, hi, hia⟩ := mem_iUnion.mp hwr
      have := (hlab k hk (fun _ _ ↦ i)).mp hi
      intro hra
      exact hia (this.symm.trans hra)
    · intro hne
      refine mem_iUnion.mpr ⟨reference ω k, ?_, ?_⟩
      · exact (hlab k hk (fun _ _ ↦ reference ω k)).mpr rfl
      · exact fun he ↦ hne he
  exact emittedWrongPrefix_congr (correct E.observed a answer) (wrong E.observed a answer)
    (fun k ↦ {ω | reference ω k = answer ω k}) (fun k ↦ {ω | reference ω k ≠ answer ω k})
    32 K ω (fun k hk ↦ hlab k hk answer) hw

omit [Fintype J] [Fintype A] in
theorem referencePrefix_integrable {answer : Ω → ℕ → Fin (N a)}
    (ha : ∀ k, Measurable (fun ω ↦ answer ω k)) (hr : ∀ k, Measurable (fun ω ↦ reference ω k)) :
    Integrable (referencePrefix a answer reference K) μ := by
  let 𝒢 : Filtration ℕ mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  exact emittedWrongPrefix_integrable 𝒢 _ _
    (fun k ↦ measurableSet_eq_fun (hr k) (ha k))
    (fun k ↦ (measurableSet_eq_fun (hr k) (ha k)).compl) 32 K

omit [Fintype J] in
/-- **The joint output-sequence certificate's price.** The expected actual
stopped error count over the first `K` choices differs from the reference
ensemble's by at most `K` times the corridor's complete failure. -/
theorem prefix_price [Countable J] (P : PrefixCertificate E a reference K) {answer : Ω → ℕ → Fin (N a)}
    (hk : AnswerKnown E.observed a answer) (hr : ∀ k, Measurable (fun ω ↦ reference ω k)) :
    |(∫ ω, actualPrefix E a answer K ω ∂μ) - ∫ ω, referencePrefix a answer reference K ω ∂μ| ≤
      K * P.corridor.failure := by
  obtain ⟨good, hgm, -, hmass, htube⟩ := P.corridor.certificate
  have ha := answer_measurable E.observed a hk
  have hI : Integrable (actualPrefix E a answer K) μ :=
    emittedWrongPrefix_integrable (trialFiltration E.observed a) _ _
      (correct_trial_measurable E.observed a hk)
      (fun k ↦ allNativeWrong_measurable E.observed a answer ha k) 32 K
  have hR := referencePrefix_integrable (μ := μ) (K := K) ha hr
  rw [← integral_sub hI hR]
  refine (abs_integral_le_integral_abs).trans ?_
  have hbound : ∀ ω, |actualPrefix E a answer K ω - referencePrefix a answer reference K ω| ≤
      goodᶜ.indicator (fun _ ↦ (K : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ good
    · rw [P.agree answer (htube ω hω), sub_self, abs_zero,
        indicator_of_notMem (show ω ∉ goodᶜ from fun h ↦ h hω)]
    · rw [indicator_of_mem hω]
      have h1 := emittedWrongPrefix_bounds (correct E.observed a answer)
        (wrong E.observed a answer) 32 K ω
      have h2 := emittedWrongPrefix_bounds (fun k ↦ {ω | reference ω k = answer ω k})
        (fun k ↦ {ω | reference ω k ≠ answer ω k}) 32 K ω
      unfold actualPrefix referencePrefix
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine (integral_mono (hI.sub hR).abs ((integrable_const (K : ℝ)).indicator hgm.compl)
    hbound).trans ?_
  rw [integral_indicator_const _ hgm.compl, smul_eq_mul, mul_comm]
  have hc : μ.real goodᶜ ≤ P.corridor.failure := by
    rw [measureReal_compl hgm, probReal_univ]
    linarith
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K)

end PrefixCertificate
end
end MindFormal.A909EvocationLaws

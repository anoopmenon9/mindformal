import MindFormal.Run.GroupsWorld.NativeTrade
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! The finite consumer asks for certificates only through its endpoint.
Each accumulated failure event is paid once. Survival is measurable at
entry; conditioning on later certificate survival is never used. -/

namespace MindFormal.GroupsWorld.NativeTradeProtocol
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N n : Bool → ℕ}
  {V Λ : Bool → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {r : ObservedContinuation μ ℱ Bool N n V Λ J} (P : NativeTradeProtocol r)

structure FiniteProtection (m : ℕ) where
  failed : ℕ → Set Ω
  accumulated : Monotone failed
  no_reverse : ∀ k < m, ∀ ω, ω ∉ failed (k + 1) →
    TradeTicket.NoReverse r (P.cut (k + 1) ω) ω (P.book k ω)

namespace FiniteProtection
variable {P} {m : ℕ} (C : P.FiniteProtection m)

omit [IsProbabilityMeasure μ] in
theorem retain (k : ℕ) (hk : k < m) (ω : Ω) (hf : ω ∉ C.failed (k + 1))
    (ht : P.owner k ω = true) : P.owner (k + 1) ω = true :=
  TradeTicket.run_target r _ ω _ _ (C.no_reverse k hk ω hf) ht

theorem initial_target (hi : ∀ ω, (P.initial ω).owner = true)
    {epsilon : ℝ} (hf : μ.real (C.failed m) ≤ epsilon) :
    μ.real {ω | P.owner m ω ≠ true} ≤ epsilon := by
  have h : ∀ k ≤ m, ∀ ω, ω ∉ C.failed k → P.owner k ω = true := by
    intro k
    induction k with
    | zero => exact fun _ ω _ ↦ hi ω
    | succ k ih =>
      intro hkm ω hfω
      apply C.retain k (by omega) ω hfω
      exact ih (by omega) ω (fun hh ↦ hfω (C.accumulated (Nat.le_succ k) hh))
  exact (measureReal_mono (fun ω hω ↦ by
    by_contra hn
    exact hω (h m le_rfl ω hn))).trans hf

end FiniteProtection

variable {X Mark : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
  [StandardBorelSpace Mark] [Nonempty Mark]

structure FiniteOpportunities (m : ℕ) (p : ℕ → ℝ) extends P.FiniteProtection m where
  coding : r.InputCoding
  enter : ℕ → Ω → X
  enter_default : X
  enter_known : ∀ k < m,
    KnownAt ℱ (fun ω ↦ (P.cut k ω : WithTop ℝ≥0)) enter_default (enter k)
  marks : ℕ → Ω → Mark
  success : ℕ → Set (OfferRecord Bool N n V Λ Mark)
  entryBefore : Bool
  deadlineClosed : Bool
  enter_measurable : ∀ k < m, Measurable (enter k)
  marks_measurable : ∀ k < m, Measurable (marks k)
  success_measurable : ∀ k < m, MeasurableSet (success k)
  survivor_at_entry : ∀ k < m,
    MeasurableSet[MeasurableSpace.comap (enter k) inferInstance]
      (certifiedSurvivor P.owner failed true k)
  native_margins : ∀ k < m, ∀ ω, ω ∉ failed (k + 1) →
    r.offerRecord (P.cut k) (fun ω ↦ P.cut (k + 1) ω) (marks k)
      entryBefore deadlineClosed ω ∈ success k →
    Nonempty (TradeTicket.Opportunity r (P.cut (k + 1) ω) ω (P.book k ω) (P.state k ω))
  hazard_range : ∀ k < m, 0 ≤ p k ∧ p k ≤ 1
  lower : ∀ k < m, ∀ᵐ ω ∂μ, ω ∈ certifiedSurvivor P.owner failed true k → p k ≤
    (r.offerKernel coding (enter k) (P.cut k) (fun ω ↦ P.cut (k + 1) ω)
      (marks k) entryBefore deadlineClosed (enter k ω)).real (success k)

namespace FiniteOpportunities
variable {P} {m : ℕ} {p : ℕ → ℝ}
  (C : P.FiniteOpportunities (X := X) (Mark := Mark) m p)

theorem transfer_bound {epsilon : ℝ} (hf : μ.real (C.failed m) ≤ epsilon) :
    μ.real {ω | P.owner m ω ≠ true} ≤
      (∏ k ∈ Finset.range m, (1 - p k)) + epsilon := by
  let E := certifiedSurvivor P.owner C.failed true
  have hstep (k : ℕ) (hk : k < m) : μ.real (E (k + 1)) ≤
      (1 - p k) * μ.real (E k) := by
    have hid := r.decodeOffer_identifies C.coding (P.cut k)
      (fun ω ↦ P.cut (k + 1) ω) (C.marks k) C.entryBefore C.deadlineClosed
    apply kernel_certified_survival_step (C.enter_measurable k hk)
      (r.measurable_offerCode C.coding (P.cut_measurable k)
        (WithTop.measurable_coe.comp (P.cut_measurable (k + 1))) (C.marks_measurable k hk))
      (measurable_decodeOffer C.coding.measurable_decode _ _) (C.success_measurable k hk)
      (C.survivor_at_entry k hk)
    · exact certifiedSurvivor_step (C.accumulated (Nat.le_succ k))
        (C.toFiniteProtection.retain k hk) (fun ω hfω hs ↦
          (C.native_margins k hk ω hfω ((congrFun hid ω) ▸ hs)).elim
            fun h ↦ h.executes r _ ω (C.no_reverse k hk ω hfω))
    · exact C.lower k hk
  have hb : ∀ k ≤ m, μ.real (E k) ≤ ∏ j ∈ Finset.range k, (1 - p j) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Finset.range_zero, Finset.prod_empty] using
        (measureReal_le_one (μ := μ) (s := E 0))
    | succ k ih =>
      intro hkm
      rw [Finset.prod_range_succ]
      exact (hstep k (by omega)).trans ((mul_le_mul_of_nonneg_left
        (ih (by omega)) (sub_nonneg.mpr (C.hazard_range k (by omega)).2)).trans_eq (mul_comm _ _))
  apply certificate_failure_once (E := E m) (failed := C.failed m) _ (hb m le_rfl) hf
  intro ω hω
  by_cases hfω : ω ∈ C.failed m
  · exact Or.inr hfω
  · exact Or.inl ⟨hω, hfω⟩

end FiniteOpportunities
end
end MindFormal.GroupsWorld.NativeTradeProtocol

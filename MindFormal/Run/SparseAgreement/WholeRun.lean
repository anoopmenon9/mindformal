import MindFormal.Run.GroupsWorld.FiniteTradeBound
import MindFormal.Tools.SparseAgreement.Waiting
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! A compatible whole-run family of the printed finite native certificates.
This is stronger than a small failure allowance at a selected endpoint. -/

namespace MindFormal.SparseAgreement
noncomputable section
open GroupsWorld MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N n : Bool → ℕ}
  {V Λ : Bool → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {r : ObservedContinuation μ ℱ Bool N n V Λ J}
  {X Mark : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
  [StandardBorelSpace Mark] [Nonempty Mark]

theorem finite_certified_survivor_bound {P : NativeTradeProtocol r} {m : ℕ} {p : ℕ → ℝ}
    (C : P.FiniteOpportunities (X := X) (Mark := Mark) m p) :
    μ.real (certifiedSurvivor P.owner C.failed true m) ≤ survivalProduct p m := by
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
  have hb : ∀ k ≤ m, μ.real (E k) ≤ survivalProduct p k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact measureReal_le_one
    | succ k ih =>
      intro hk
      rw [survivalProduct, Finset.prod_range_succ]
      exact (hstep k (by omega)).trans ((mul_le_mul_of_nonneg_left
        (ih (by omega)) (sub_nonneg.mpr (C.hazard_range k (by omega)).2)).trans_eq (mul_comm _ _))
  exact hb m le_rfl

structure WholeOpportunities (P : NativeTradeProtocol r) (p : ℕ → ℝ) where
  failed : ℕ → Set Ω
  finite : ∀ m, P.FiniteOpportunities (X := X) (Mark := Mark) m p
  same_failure : ∀ m, (finite m).failed = failed

namespace WholeOpportunities
variable {P : NativeTradeProtocol r} {p : ℕ → ℝ}
  (C : WholeOpportunities (X := X) (Mark := Mark) P p)

def neverFails : Set Ω := {ω | ∀ m, ω ∉ C.failed m}

theorem survivor_bound (m : ℕ) :
    μ.real (certifiedSurvivor P.owner C.failed true m) ≤ survivalProduct p m := by
  simpa only [C.same_failure m] using finite_certified_survivor_bound (C.finite m)

theorem retain (ω : Ω) (hf : ω ∈ C.neverFails) {k j : ℕ} (hkj : k ≤ j)
    (hk : P.owner k ω = true) : P.owner j ω = true := by
  induction j, hkj using Nat.le_induction with
  | base => exact hk
  | succ j _ ih =>
    apply (C.finite (j + 1)).toFiniteProtection.retain j (Nat.lt_succ_self j) ω _ ih
    simpa only [C.same_failure (j + 1)] using hf (j + 1)

theorem eventual_retention
    (hz : Tendsto (survivalProduct p) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ω ∈ C.neverFails → ∃ k, ∀ j ≥ k, P.owner j ω = true := by
  let S : Set Ω := {ω | ω ∈ C.neverFails ∧ ∀ k, P.owner k ω ≠ true}
  have hs : μ S = 0 := by
    apply measure_zero_of_real_bounds hz
    intro m
    apply (measureReal_mono (show S ⊆ certifiedSurvivor P.owner C.failed true m from
      fun ω hω ↦ ⟨hω.2 m, hω.1 m⟩)).trans (C.survivor_bound m)
  have ha : ∀ᵐ ω ∂μ, ω ∉ S := by
    rw [ae_iff]
    simpa using hs
  filter_upwards [ha] with ω hω hf
  have hh : ∃ k, P.owner k ω = true := by
    by_contra hn
    exact hω ⟨hf, fun k hk ↦ hn ⟨k, hk⟩⟩
  obtain ⟨k, hk⟩ := hh
  exact ⟨k, fun j hj ↦ C.retain ω hf hj hk⟩

theorem first_survival_bound (hwhole : μ (⋃ m, C.failed m) = 0) (m : ℕ) :
    μ.real (firstSurvivors P.owner true m) ≤ survivalProduct p m := by
  have hf : μ.real ((C.finite m).failed m) ≤ 0 := by
    rw [C.same_failure m]
    exact (measureReal_mono (subset_iUnion (fun m ↦ C.failed m) m)).trans_eq
      (by simp [Measure.real, hwhole])
  have hb := (C.finite m).transfer_bound hf
  rw [add_zero] at hb
  exact (measureReal_mono (show firstSurvivors P.owner true m ⊆
    {ω | P.owner m ω ≠ true} from fun ω hω ↦ hω m le_rfl)).trans hb

end WholeOpportunities
end
end MindFormal.SparseAgreement

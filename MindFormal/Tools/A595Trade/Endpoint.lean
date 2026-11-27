import MindFormal.Tools.A595Trade.Blocks
import MindFormal.Tools.A595Trade.Bernoulli
set_option linter.style.header false

/-! Artificial ones after target/failure are proof bookkeeping only.
One accumulated failure event pays for the complete finite continuation. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def trialCount {Ω : Type*} (success : ℕ → Set Ω) (m : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.range m, if ω ∈ success j then 1 else 0

def terminatedTrials {Ω : Type*} (N K : ℕ) (h : ℕ → Ω → Finset ℕ)
    (failed : ℕ → Set Ω) (m : ℕ) : Set Ω :=
  {ω | h m ω = top N K ∨ ω ∈ failed (m+1) ∨ h (m+1) ω ≠ h m ω}

theorem rankRoute_target_later {N K : ℕ} {h : ℕ → Finset ℕ} (hr : RankRoute N K h)
    {m n : ℕ} (hm : h m = top N K) (hn : m ≤ n) : h n = top N K := by
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n hn ih => exact rankRoute_no_departure hr ih

theorem unfinished_bookkeeping {Ω : Type*} {N K m L : ℕ} (hK : K ≤ N)
    (h : ℕ → Ω → Finset ℕ) (failed : ℕ → Set Ω) (hf : Monotone failed) (ω : Ω)
    (hno : ω ∉ failed m) (hr : RankPrefix N K (fun j ↦ h j ω) m)
    (hL : deficit N K (h 0 ω) = L) (hn : h m ω ≠ top N K) :
    trialCount (terminatedTrials N K h failed) m ω < L := by
  have hroute := rankPrefix_frozen hr
  have hearly (j : ℕ) (hj : j ≤ m) : h j ω ≠ top N K := by
    intro ht
    have ht' : frozen (fun j ↦ h j ω) m j = top N K := by
      simpa only [frozen, min_eq_left hj] using ht
    have hh := rankRoute_target_later hroute ht' hj
    exact hn (by simpa only [frozen, min_self] using hh)
  have hcount : trialCount (terminatedTrials N K h failed) m ω =
      progressCount (fun j ↦ h j ω) m := by
    unfold trialCount progressCount
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := Finset.mem_range.mp hj
    have hnf : ω ∉ failed (j+1) := fun hh ↦ hno (hf (by omega) hh)
    by_cases he : h (j+1) ω = h j ω <;>
      simp [terminatedTrials, hearly j hjm.le, hnf, he]
  have ha := rankRoute_accounting hroute m
  rw [progressCount_frozen] at ha
  have hd : 0 < deficit N K (h m ω) := by
    exact Nat.pos_of_ne_zero (fun hz ↦ hn
      ((deficit_zero_iff hK (hr.1 m le_rfl).1 (hr.1 m le_rfl).2).mp hz))
  simp only [frozen, min_self, zero_min] at ha
  rw [hcount]
  omega

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem terminated_conditional_lower (past : MeasurableSpace Ω) (hsub : past ≤ mΩ)
    {terminated success : Set Ω} (ht : MeasurableSet[past] terminated)
    (hs : MeasurableSet[mΩ] success) (hinc : terminated ⊆ success)
    {p : ℝ} (hp : p ≤ 1)
    (hl : ∀ᵐ ω ∂μ, ω ∉ terminated → p ≤ μ[success.indicator (1 : Ω → ℝ) | past] ω) :
    ∀ᵐ ω ∂μ, p ≤ μ[success.indicator (1 : Ω → ℝ) | past] ω := by
  have hi : Integrable (terminated.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hsub _ ht)
  have hj : Integrable (success.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator hs
  have he := condExp_of_stronglyMeasurable hsub
    (show StronglyMeasurable[past] (terminated.indicator (1 : Ω → ℝ)) from
      (stronglyMeasurable_const).indicator ht) hi
  have hm := condExp_mono (m := past) hi hj (.of_forall fun ω ↦ by
    by_cases htω : ω ∈ terminated
    · simp only [indicator_of_mem htω, indicator_of_mem (hinc htω)]
      exact le_rfl
    · simp only [indicator_of_notMem htω]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [he] at hm
  filter_upwards [hl, hm] with ω hlω hmω
  by_cases htω : ω ∈ terminated
  · rw [indicator_of_mem htω] at hmω
    exact hp.trans hmω
  · exact hlω htω

theorem finite_endpoint_bound {N K L : ℕ} (hK : K ≤ N)
    (h : ℕ → Ω → Finset ℕ) (failed : ℕ → Set Ω) (hf : Monotone failed)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hm : Monotone past) (hknown : ∀ j, MeasurableSet[past (j + 1)]
      (terminatedTrials N K h failed j))
    (hstop : ∀ j, MeasurableSet[past j] {ω | h j ω = top N K ∨ ω ∈ failed j})
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hl : ∀ j, ∀ᵐ ω ∂μ, h j ω ≠ top N K → ω ∉ failed j → p j ≤
      μ[(terminatedTrials N K h failed j).indicator (1 : Ω → ℝ) | past j] ω)
    (m : ℕ) (hr : ∀ ω, ω ∉ failed m → RankPrefix N K (fun j ↦ h j ω) m)
    (hL : ∀ ω, deficit N K (h 0 ω) = L) {epsilon : ℝ}
    (hfail : μ.real (failed m) ≤ epsilon) :
    μ.real {ω | h m ω ≠ top N K} ≤ min 1 (bernoulliTail p m L + epsilon) := by
  let S := terminatedTrials N K h failed
  have hS (j : ℕ) : MeasurableSet (S j) := hsub (j+1) _ (hknown j)
  have hc (j : ℕ) : Measurable[past j] (trialCount S j) := by
    apply Finset.measurable_sum
    intro k hk
    apply Measurable.ite _ measurable_const measurable_const
    exact hm (by have := Finset.mem_range.mp hk; omega) _ (hknown k)
  have hlower (j : ℕ) : ∀ᵐ ω ∂μ, p j ≤ μ[(S j).indicator (1 : Ω → ℝ) | past j] ω := by
    apply terminated_conditional_lower (mΩ := mΩ) (past j) (hsub j) (hstop j) (hS j)
      (fun ω hω ↦ by
        rcases hω with ht | ht
        · exact Or.inl ht
        · exact Or.inr (Or.inl (hf (Nat.le_succ j) ht))) (hp j).2
    filter_upwards [hl j] with ω hω hn
    exact hω (fun ht ↦ hn (Or.inl ht)) (fun ht ↦ hn (Or.inr ht))
  have hb := adapted_bernoulli_domination past hsub (trialCount S) S hc hS
    (fun _ ↦ by simp [trialCount])
    (fun j ω ↦ by simp only [trialCount, Finset.sum_range_succ]) p hp hlower m L
  apply le_min (measureReal_le_one (μ := μ))
  apply GroupsWorld.certificate_failure_once (E := {ω | trialCount S m ω < L})
    (failed := failed m) _ hb hfail
  intro ω hω
  by_cases ht : ω ∈ failed m
  · exact Or.inr ht
  · exact Or.inl (unfinished_bookkeeping hK h failed hf ω ht (hr ω ht) (hL ω) hω)

end
end MindFormal.A595Trade

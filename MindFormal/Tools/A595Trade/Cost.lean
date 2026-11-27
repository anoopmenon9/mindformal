import MindFormal.Tools.A595Trade.Hazard
set_option linter.style.header false

/-! The waiting argument depends only on an integer budget. In the
common-price corner this budget is the number of missing top holders,
rather than their larger rank deficit. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

def costCount (C : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if C (j + 1) < C j then 1 else 0

theorem cost_accounting {C : ℕ → ℕ} {T : ℕ}
    (hc : ∀ j < T, C (j + 1) ≤ C j) : costCount C T + C T ≤ C 0 := by
  have hb : ∀ m ≤ T, costCount C m + C m ≤ C 0 := by
    intro m hm
    induction m with
    | zero => simp [costCount]
    | succ m ih =>
      have hi := ih (by omega)
      have hs := hc m (by omega)
      rw [costCount, Finset.sum_range_succ]
      change costCount C m + (if C (m + 1) < C m then 1 else 0) + _ ≤ _
      split_ifs <;> omega
  exact hb T le_rfl

def costTrials {Ω : Type*} (C : ℕ → Ω → ℕ) (failed : ℕ → Set Ω) (j : ℕ) : Set Ω :=
  {ω | C j ω = 0 ∨ ω ∈ failed (j + 1) ∨ C (j + 1) ω < C j ω}

theorem cost_unfinished {Ω : Type*} (C : ℕ → Ω → ℕ) (failed : ℕ → Set Ω)
    (hf : Monotone failed) {m L : ℕ} (ω : Ω) (hno : ω ∉ failed m)
    (hc : ∀ j < m, C (j + 1) ω ≤ C j ω) (hL : C 0 ω = L) (hn : C m ω ≠ 0) :
    trialCount (costTrials C failed) m ω < L := by
  have hmono {j k : ℕ} (hjk : j ≤ k) (hkm : k ≤ m) : C k ω ≤ C j ω := by
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hc k (by omega)).trans (ih (by omega))
  have heq : trialCount (costTrials C failed) m ω = costCount (fun j ↦ C j ω) m := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := Finset.mem_range.mp hj
    have hjn : C j ω ≠ 0 := by have := hmono hjm.le le_rfl; omega
    have hjf : ω ∉ failed (j + 1) := fun hh ↦ hno (hf (by omega) hh)
    simp [costTrials, hjn, hjf]
  have hb := cost_accounting (C := fun j ↦ C j ω) hc
  rw [heq]
  omega

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_cost_endpoint {L : ℕ} (C : ℕ → Ω → ℕ)
    (failed : ℕ → Set Ω) (hf : Monotone failed)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ) (hmono : Monotone past)
    (hknown : ∀ j, MeasurableSet[past (j + 1)] (costTrials C failed j))
    (hstop : ∀ j, MeasurableSet[past j] {ω | C j ω = 0 ∨ ω ∈ failed j})
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hl : ∀ j, ∀ᵐ ω ∂μ, C j ω ≠ 0 → ω ∉ failed j → p j ≤
      μ[(costTrials C failed j).indicator (1 : Ω → ℝ) | past j] ω)
    (m : ℕ) (hc : ∀ ω, ω ∉ failed m → ∀ j < m, C (j + 1) ω ≤ C j ω)
    (hL : ∀ ω, C 0 ω = L) {ε : ℝ} (hfail : μ.real (failed m) ≤ ε) :
    μ.real {ω | C m ω ≠ 0} ≤ min 1 (bernoulliTail p m L + ε) := by
  let S := costTrials C failed
  have hS (j : ℕ) : MeasurableSet (S j) := hsub (j + 1) _ (hknown j)
  have hcount (j : ℕ) : Measurable[past j] (trialCount S j) := by
    apply Finset.measurable_sum
    intro k hk
    exact Measurable.ite (hmono (by have := Finset.mem_range.mp hk; omega) _ (hknown k))
      measurable_const measurable_const
  have hl' (j : ℕ) : ∀ᵐ ω ∂μ, p j ≤ μ[(S j).indicator (1 : Ω → ℝ) | past j] ω := by
    apply terminated_conditional_lower (mΩ := mΩ) (past j) (hsub j) (hstop j) (hS j)
      (fun ω hω ↦ by
        rcases hω with ht | ht
        · exact Or.inl ht
        · exact Or.inr (Or.inl (hf (Nat.le_succ j) ht))) (hp j).2
    filter_upwards [hl j] with ω hlω hn
    exact hlω (fun hz ↦ hn (Or.inl hz)) (fun hz ↦ hn (Or.inr hz))
  have hb := adapted_bernoulli_domination past hsub (trialCount S) S hcount hS
    (fun _ ↦ by simp [trialCount])
    (fun j ω ↦ by simp only [trialCount, Finset.sum_range_succ]) p hp hl' m L
  apply le_min (measureReal_le_one (μ := μ))
  apply GroupsWorld.certificate_failure_once (E := {ω | trialCount S m ω < L})
    (failed := failed m) _ hb hfail
  intro ω hω
  by_cases ht : ω ∈ failed m
  · exact Or.inr ht
  · exact Or.inl (cost_unfinished C failed hf ω ht (hc ω ht) (hL ω) hω)

theorem expected_cost_wait {L : ℕ} (C : ℕ → Ω → ℕ)
    (hc : ∀ᵐ ω ∂μ, ∀ j, C (j + 1) ω ≤ C j ω) (hL : ∀ᵐ ω ∂μ, C 0 ω = L)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hu : ∀ j, MeasurableSet[past j] {ω | C j ω ≠ 0})
    (hm : ∀ j, MeasurableSet {ω | C (j + 1) ω < C j ω})
    {p : ℝ} (hp : 0 < p)
    (hl : ∀ j, ∀ᵐ ω ∂μ, C j ω ≠ 0 → p ≤
      μ[({ω | C (j + 1) ω < C j ω}).indicator (1 : Ω → ℝ) | past j] ω) :
    (∫⁻ ω, SparseAgreement.extendedWait (fun j ↦ {ω | C j ω ≠ 0}) ω ∂μ) ≤
      ENNReal.ofReal ((L:ℝ)/p) := by
  let P := fun j ↦ {ω | C (j + 1) ω < C j ω}
  have hb : ∀ᵐ ω ∂μ, ∀ m, trialCount P m ω ≤ L := by
    filter_upwards [hc, hL] with ω hcω hLω m
    have h := cost_accounting (C := fun j ↦ C j ω) (T := m) (fun j (_ : j < m) ↦ hcω j)
    change costCount (fun j ↦ C j ω) m + C m ω ≤ C 0 ω at h
    have he : trialCount P m ω = costCount (fun j ↦ C j ω) m := by
      unfold trialCount costCount
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : C (j + 1) ω < C j ω <;> simp [P, hj]
    rw [he]
    omega
  have hsum (m : ℕ) : (∑ j ∈ Finset.range m, μ.real {ω | C j ω ≠ 0}) ≤ (L:ℝ)/p := by
    rw [le_div_iff₀ hp]
    calc
      _ = ∑ j ∈ Finset.range m, p * μ.real {ω | C j ω ≠ 0} := by
        rw [mul_comm, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range m, μ.real (P j) := Finset.sum_le_sum (fun j _ ↦
        progress_probability (mΩ := mΩ) (past j) (hsub j) (hu j) (hm j) (hl j))
      _ ≤ _ := probability_budget P hm hb m
  rw [SparseAgreement.lintegral_extendedWait (fun j ↦ hsub j _ (hu j))]
  apply ENNReal.tsum_le_of_sum_range_le
  intro m
  calc
    _ = ∑ j ∈ Finset.range m, ENNReal.ofReal (μ.real {ω | C j ω ≠ 0}) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (ofReal_measureReal (μ := μ) (s := {ω | C j ω ≠ 0})).symm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range m, μ.real {ω | C j ω ≠ 0}) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hsum m)

end
end MindFormal.A595Trade

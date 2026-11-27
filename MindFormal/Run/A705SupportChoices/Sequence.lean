import MindFormal.Run.A705SupportChoices.Race
import MindFormal.Run.A678NativeEncounter.Events

set_option linter.style.header false

/-! 16.24's finite successive certificates. Each block's certificate holds on its
own event, with a failure bound conditional on the preceding certified history;
all blocks read the one native record, so each later release is the actual
earlier hit plus the refractory pause. No independence and no reset is used. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Successive conditional failure bounds compose to `1 - Σ Q_j`. The bound for
block `j` is conditional on the history certified by blocks `0, …, j-1`. -/
theorem conditional_chain (G : ℕ → Set Ω) (hG : ∀ j, MeasurableSet (G j)) (Q : ℕ → ℝ)
    (hQ : ∀ j, 0 ≤ Q j) (m : ℕ)
    (hcond : ∀ j < m, μ.real ((⋂ k ∈ Finset.range j, G k) ∩ (G j)ᶜ) ≤
      Q j * μ.real (⋂ k ∈ Finset.range j, G k)) :
    1 - ∑ j ∈ Finset.range m, Q j ≤ μ.real (⋂ k ∈ Finset.range m, G k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun j hj ↦ hcond j (Nat.lt_succ_of_lt hj))
    have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := ⋂ k ∈ Finset.range m, G k) (hG m)
    have hc := hcond m (Nat.lt_succ_self m)
    have hle : μ.real (⋂ k ∈ Finset.range m, G k) ≤ 1 := measureReal_le_one
    have hinter : (⋂ k ∈ Finset.range (m + 1), G k) = (⋂ k ∈ Finset.range m, G k) ∩ G m := by
      ext ω
      simp only [Finset.mem_range, mem_iInter, mem_inter_iff]
      constructor
      · intro h; exact ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)⟩
      · intro h k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact h.1 k hk
        · exact h.2
    rw [hinter, Finset.sum_range_succ]
    rw [sdiff_eq] at hsplit
    have hQm := mul_le_mul_of_nonneg_left hle (hQ m)
    nlinarith

variable {A J : Type*} [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Native successive certificates on one record: joint success at least
`1 - Σ Q_j`, with every later release the actual hit plus the refractory pause. -/
theorem successive_marks (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (c : Bool) (m : ℕ) (slot : ℕ → ℕ) (w : ℕ → Fin (N a)) (lo hi : ℕ → ℝ)
    (G : ℕ → Set Ω) (hG : ∀ j, MeasurableSet (G j)) (Q : ℕ → ℝ) (hQ : ∀ j, 0 ≤ Q j)
    (certified : ∀ j < m, ∀ ω ∈ G j, ∃ t ∈ Icc (lo j) (hi j),
      (E.observed.records H ω a c).val.val (slot j) = (t, Sum.inl (w j)))
    (hcond : ∀ j < m, μ.real ((⋂ k ∈ Finset.range j, G k) ∩ (G j)ᶜ) ≤
      Q j * μ.real (⋂ k ∈ Finset.range j, G k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - ∑ j ∈ Finset.range m, Q j ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ j < m, ∃ t ∈ Icc (lo j) (hi j),
        (E.observed.records H ω a c).val.val (slot j) = (t, Sum.inl (w j)) ∧
        E.observed.nativeRelease H ω a c (slot j + 1) = t + (E.observed.member a).pause c := by
  refine ⟨⋂ k ∈ Finset.range m, G k, Finset.measurableSet_biInter _ fun k _ ↦ hG k,
    conditional_chain G hG Q hQ m hcond, fun ω hω j hj ↦ ?_⟩
  have hωj : ω ∈ G j := (mem_iInter₂.mp hω) j (Finset.mem_range.mpr hj)
  obtain ⟨t, ht, he⟩ := certified j hj ω hωj
  exact ⟨t, ht, he, A678NativeEncounter.release_next E H ω a c (slot j) t (w j) he⟩

end
end MindFormal.A705SupportChoices

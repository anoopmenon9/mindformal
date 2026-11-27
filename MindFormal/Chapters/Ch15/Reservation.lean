import MindFormal.Chapters.Ch15.Transactions
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A binary antitone finite grid is exactly one initial segment, with
endpoint cuts for all-accept and all-refuse. Indices are the declared
increasing order of tested represented prices. -/
theorem binary_grid_cutoff {K : ℕ} (A : Fin K → ℝ)
    (binary : ∀ j, A j = 0 ∨ A j = 1) (ordered : Antitone A) :
    ∃ cut : ℕ, cut ≤ K ∧ ∀ j, A j = if j.val < cut then 1 else 0 := by
  classical
  let refused := Finset.univ.filter (fun j ↦ A j = 0)
  by_cases hn : refused.Nonempty
  · let r := refused.min' hn
    have hr : A r = 0 := (Finset.mem_filter.mp (Finset.min'_mem refused hn)).2
    refine ⟨r.val,r.isLt.le,fun j ↦ ?_⟩
    split_ifs with hj
    · rcases binary j with h | h
      · have hm : r ≤ j := Finset.min'_le refused j (by simp [refused,h])
        exact False.elim (not_le_of_gt hj hm)
      · exact h
    · have hle : r ≤ j := le_of_not_gt hj
      have h := ordered hle
      rw [hr] at h
      rcases binary j with hz | ho
      · exact hz
      · linarith
  · refine ⟨K,le_rfl,fun j ↦ ?_⟩
    rw [ite_eq_left j.isLt]
    rcases binary j with h | h
    · exact False.elim (hn ⟨j,by simp [refused,h]⟩)
    · exact h

/-- TX1 paragraph 6: a common deterministic reservation cut on the tested
price grid exists iff responses are binary, history independent, monotone,
and have no remaining probability for deferral or third outcomes. Both
acceptance and refusal masses are retained in the equivalence. -/
theorem reservation_grid_iff {Context : Type*} [Nonempty Context] {K : ℕ}
    (A R : Context → Fin K → ℝ) :
    (∃ cut : ℕ, cut ≤ K ∧ ∀ h j,
      A h j = (if j.val < cut then 1 else 0) ∧
      R h j = (if j.val < cut then 0 else 1)) ↔
    (∀ h j, A h j + R h j = 1) ∧
    (∀ h j, A h j = 0 ∨ A h j = 1) ∧
    (∀ h h' j, A h j = A h' j) ∧
    (∀ h, Antitone (A h)) := by
  classical
  constructor
  · rintro ⟨cut,_,hc⟩
    refine ⟨fun h j ↦ ?_,fun h j ↦ ?_,fun h h' j ↦ ?_,fun h i j hij ↦ ?_⟩
    · rw [(hc h j).1,(hc h j).2]; split_ifs <;> norm_num
    · rw [(hc h j).1]; split_ifs <;> simp
    · rw [(hc h j).1,(hc h' j).1]
    · rw [(hc h i).1,(hc h j).1]
      have hij' : i.val ≤ j.val := hij
      split_ifs <;> norm_num; omega
  · rintro ⟨mass,binary,same,ordered⟩
    let h0 : Context := Classical.choice inferInstance
    obtain ⟨cut,hcut,hc⟩ := binary_grid_cutoff (A h0) (binary h0) (ordered h0)
    refine ⟨cut,hcut,fun h j ↦ ?_⟩
    have ha : A h j = if j.val < cut then 1 else 0 := (same h h0 j).trans (hc j)
    refine ⟨ha,?_⟩
    have hm := mass h j
    split_ifs at ha ⊢ <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The grid test on the actual native own-noise responses. Each tested
history/offer supplies its complete physical experiment and finite window;
only its declared ACCEPT and REFUSE labels are counted. Other outputs and
deferral are not silently renamed refusal. -/
theorem reservation_native_iff {Context : Type*} [Nonempty Context] {K : ℕ}
    (E : Context → Fin K → StateExperiment Ω N n T Λ J)
    (H : Context → Fin K → ℝ≥0) (slot : Context → Fin K → ℕ) (accept refuse : Fin N) :
    let A := fun h j ↦ (E h j).ground.μ.real
      {ω | ((E h j).supportRecord (H h j) false (slot h j) ω).2 = Sum.inl accept}
    let R := fun h j ↦ (E h j).ground.μ.real
      {ω | ((E h j).supportRecord (H h j) false (slot h j) ω).2 = Sum.inl refuse}
    (∃ cut : ℕ, cut ≤ K ∧ ∀ h j,
      A h j = (if j.val < cut then 1 else 0) ∧ R h j = (if j.val < cut then 0 else 1)) ↔
    (∀ h j, A h j + R h j = 1) ∧ (∀ h j, A h j = 0 ∨ A h j = 1) ∧
      (∀ h h' j, A h j = A h' j) ∧ (∀ h, Antitone (A h)) :=
  reservation_grid_iff _ _

end
end MindFormal.Transactions

import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set

/-- A strict improvement on every closed prefix prevents a first exit.
The hypothesis is a deterministic estimate, not a supplied native tube. -/
theorem finite_strict_barrier {K : Type*} [Finite K] (f : K → ℝ → ℝ)
    {H R : ℝ} (hc : ∀ k,Continuous (f k))
    (h0 : ∀ k,f k 0<R)
    (hstep : ∀ t∈Icc (0 : ℝ) H,
      (∀ s∈Icc (0 : ℝ) t,∀ k,f k s ≤ R) → ∀ k,f k t<R) :
    ∀ t∈Icc (0 : ℝ) H,∀ k,f k t<R := by
  let Bad : Set ℝ := Icc 0 H ∩ ⋃ k,{t | R ≤ f k t}
  have hclosed : IsClosed Bad := isClosed_Icc.inter
    (isClosed_iUnion_of_finite fun k ↦ isClosed_le continuous_const (hc k))
  have hempty : Bad=∅ := by
    by_contra hn
    have hne : Bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hn
    have hbdd : BddBelow Bad := ⟨0,fun t ht ↦ ht.1.1⟩
    let a := sInf Bad
    have ha : a∈Bad := hclosed.csInf_mem hne hbdd
    have ha0 : 0<a := by
      have hz : a≠0 := by
        intro hz
        obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha.2
        rw [hz] at hk
        exact (not_le.mpr (h0 k)) hk
      exact lt_of_le_of_ne ha.1.1 (Ne.symm hz)
    have hbefore (s : ℝ) (hs : s∈Ico (0 : ℝ) a) (k : K) : f k s ≤ R := by
      have hnot : s∉Bad := fun hh ↦ (not_le.mpr hs.2) (csInf_le hbdd hh)
      by_contra hh
      exact hnot ⟨⟨hs.1,hs.2.le.trans ha.1.2⟩,
        Set.mem_iUnion.mpr ⟨k,(not_le.mp hh).le⟩⟩
    have hprefix (s : ℝ) (hs : s∈Icc (0 : ℝ) a) (k : K) : f k s ≤ R := by
      apply le_on_closure (fun z hz ↦ hbefore z hz k) (hc k).continuousOn
        continuous_const.continuousOn
      simpa only [closure_Ico (ne_of_lt ha0)] using hs
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha.2
    exact (not_le.mpr (hstep a ha.1 hprefix k)) hk
  intro t ht k
  by_contra hh
  have htB : t∈Bad := ⟨ht,Set.mem_iUnion.mpr ⟨k,not_lt.mp hh⟩⟩
  simp only [hempty,Set.mem_empty_iff_false] at htB

end
end MindFormal.A695LogicPaper.TC7

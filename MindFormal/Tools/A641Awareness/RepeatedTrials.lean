import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Independent future trials with uniformly small missed-opportunity
mass force arbitrarily late successes. No stopping-time restart or
recurrence hypothesis is supplied. The compact cutoff may depend on the
chosen probability allowance. -/
theorem recurrent_trials (ℱ : Filtration ℕ mΩ) (V : ℕ → Set Ω)
    (hV : ∀ n,MeasurableSet[ℱ n] (V n))
    (trials : ∀ ε : ℝ,0 < ε → ∃ (C T : ℕ → Set Ω) (p : ℝ),0 < p ∧
      (∀ n,MeasurableSet[ℱ n] (C n)) ∧ (∀ n,MeasurableSet (T n)) ∧
      (∀ n,μ.real (T n)=p) ∧ (∀ n,μ.real ((C n)ᶜ) ≤ ε) ∧
      (∀ n,∀ D : Set Ω,MeasurableSet[ℱ n] D →
        μ.real (D ∩ T n)=μ.real D*p) ∧
      (∀ n,∀ᵐ ω ∂μ,ω ∈ C n ∩ T n → ω ∈ V (n+1))) :
    ∀ᵐ ω ∂μ,∀ N : ℕ,∃ n,N ≤ n ∧ ω ∈ V n := by
  have hnull (N : ℕ) : μ {ω | ∀ n,N ≤ n → ω ∉ V n}=0 := by
    let E : Set Ω := {ω | ∀ n,N ≤ n → ω ∉ V n}
    have hreal : μ.real E=0 := by
      apply le_antisymm _ measureReal_nonneg
      by_contra hbad
      have he : 0 < μ.real E := lt_of_not_ge hbad
      obtain ⟨C,T,p,hp,hC,hT,hmass,hsmall,hind,hgood⟩ := trials (μ.real E/2) (half_pos he)
      let A (n : ℕ) : Set Ω := ⋂ k ∈ Finset.range (n+1),(V (N+k))ᶜ
      let D (n : ℕ) : Set Ω := (A n ∩ C (N+n)) ∩ T (N+n)
      have hA (n : ℕ) : MeasurableSet[ℱ (N+n)] (A n) := by
        apply MeasurableSet.iInter
        intro k
        apply MeasurableSet.iInter
        intro hk
        have hk' := Finset.mem_range.mp hk
        exact (ℱ.mono (by omega : N+k ≤ N+n)) _ (hV (N+k)) |>.compl
      have hAm (n : ℕ) : MeasurableSet (A n) := (ℱ.le _) _ (hA n)
      have hDm (n : ℕ) : MeasurableSet (D n) :=
        ((hAm n).inter ((ℱ.le _) _ (hC _))).inter (hT _)
      have hEA (n : ℕ) : E ⊆ A n := by
        intro ω hω
        exact mem_iInter.mpr fun k ↦ mem_iInter.mpr fun _ ↦ hω (N+k) (by omega)
      have hlow (n : ℕ) : p*(μ.real E/2) ≤ μ.real (D n) := by
        have hdecomp : A n ⊆ (A n ∩ C (N+n)) ∪ (C (N+n))ᶜ := by
          intro ω hω
          by_cases hc : ω ∈ C (N+n)
          · exact Or.inl ⟨hω,hc⟩
          · exact Or.inr hc
        have hb := (measureReal_mono (μ:=μ) hdecomp).trans (measureReal_union_le _ _)
        have hmono := measureReal_mono (μ:=μ) (hEA n)
        have hi := hind (N+n) (A n ∩ C (N+n)) ((hA n).inter (hC _))
        change μ.real (D n)=μ.real (A n ∩ C (N+n))*p at hi
        rw [hi]
        nlinarith [hsmall (N+n)]
      have hdislt (n k : ℕ) (hlt : n < k) : AEDisjoint μ (D n) (D k) := by
        rw [AEDisjoint,measure_eq_zero_iff_ae_notMem]
        filter_upwards [hgood (N+n)] with ω hg hn
        have hn' := hn.1
        have hk := hn.2
        have hv := hg ⟨hn'.1.2,hn'.2⟩
        have hnV : ω ∉ V (N+(n+1)) := mem_iInter.mp (mem_iInter.mp hk.1.1 (n+1))
          (by simp;omega)
        exact hnV (by simpa only [Nat.add_assoc] using hv)
      have hdis : Pairwise (fun n k ↦ AEDisjoint μ (D n) (D k)) := by
        intro n k hnk
        rcases lt_or_gt_of_ne hnk with h | h
        · exact hdislt n k h
        · exact (hdislt k n h).symm
      have hc : 0 < p*(μ.real E/2) := mul_pos hp (half_pos he)
      obtain ⟨m,hm⟩ := exists_nat_gt (1/(p*(μ.real E/2)))
      have hsum := measureReal_biUnion_finset₀ (μ:=μ) (s:=Finset.range m) (f:=D)
        (fun n _ k _ hnk ↦ hdis hnk) (fun n _ ↦ (hDm n).nullMeasurableSet)
      have hle : (∑ n ∈ Finset.range m,μ.real (D n)) ≤ 1 := by
        rw [← hsum]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      have hl := Finset.sum_le_sum (s:=Finset.range m) (fun n _ ↦ hlow n)
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hl
      have ht : 1 < (m:ℝ)*(p*(μ.real E/2)) := (div_lt_iff₀ hc).mp hm
      linarith
    exact (measureReal_eq_zero_iff).mp hreal
  have hh := ae_all_iff.mpr fun N ↦ show ∀ᵐ ω ∂μ,¬ (∀ n,N ≤ n → ω ∉ V n) from
    (by simpa only [ae_iff,not_not] using hnull N)
  filter_upwards [hh] with ω hω N
  have h := hω N
  simp only [not_forall,not_not] at h
  obtain ⟨n,hn,hv⟩ := h
  exact ⟨n,hn,hv⟩

end
end MindFormal.A641Awareness

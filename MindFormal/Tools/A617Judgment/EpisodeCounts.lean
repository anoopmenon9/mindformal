import MindFormal.Tools.A617Judgment.EpisodeGridFinite
set_option linter.style.header false

/-! Counts of the constructed Poisson measure are the actual finite
atom counts of the chronological schedule on a bounded window. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open LevyStochCalc.Poisson
open scoped ENNReal
variable {I : Type*}

theorem key_injective (ω : Space (I → I)) :
    Function.Injective (fun p : ℕ × ℕ ↦ key ω p.1 p.2) := by
  intro p q hpq
  exact congrArg (fun z ↦ ofLex (ofLex z).2) hpq

theorem keys_disjoint (ω : Space (I → I)) (K : ℕ) :
    Set.PairwiseDisjoint (↑(range K) : Set ℕ)
      (fun n ↦ (range (ω n).1.down).image (key ω n)) := by
  intro n _ m _ hnm
  apply Finset.disjoint_left.2
  intro z hz hw
  obtain ⟨j,_,hj⟩ := Finset.mem_image.1 hz
  obtain ⟨k,_,hk⟩ := Finset.mem_image.1 hw
  have hh : (n,j) = (m,k) := key_injective ω (hj.trans hk.symm)
  exact hnm (congrArg Prod.fst hh)

theorem sum_keys {R : Type*} [AddCommMonoid R]
    (ω : Space (I → I)) (K : ℕ) (f : TimedIndex → R) :
    ∑ z ∈ keys ω K, f z = ∑ n ∈ range K, ∑ j ∈ range (ω n).1.down, f (key ω n j) := by
  rw [keys,Finset.sum_biUnion (keys_disjoint ω K)]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_image
  intro j _ k _ hjk
  have hh : (n,j) = (n,k) := key_injective ω hjk
  exact congrArg Prod.snd hh

theorem sum_schedule {R : Type*} [AddCommMonoid R]
    (ω : Space (I → I)) (K : ℕ) (f : (ℝ × (I → I)) → R) :
    ((schedule ω K).map f).sum =
      ∑ n ∈ range K, ∑ j ∈ range (ω n).1.down, f (point ω n j) := by
  unfold schedule
  rw [List.map_map]
  simp only [Function.comp_def]
  have he := ((Finset.sort_perm_toList (keys ω K) (· ≤ ·)).map
    (fun z ↦ f ((ofLex z).1,(keyPoint ω z).2))).sum_eq
  rw [he]
  have hs : (((keys ω K).toList).map
      (fun z ↦ f ((ofLex z).1,(keyPoint ω z).2))).sum =
      ∑ z ∈ keys ω K, f ((ofLex z).1,(keyPoint ω z).2) := by
    exact Finset.sum_map_toList _ _
  rw [hs,sum_keys]
  rfl

variable [MeasurableSpace I]

open Classical in
theorem finitePart_apply (ω : Space (I → I)) (K : ℕ)
    (B : Set (ℝ × (I → I))) (hB : MeasurableSet B) :
    finitePart ω K B = ((schedule ω K).map (fun e ↦ if e ∈ B then (1 : ℝ≥0∞) else 0)).sum := by
  rw [sum_schedule]
  unfold finitePart pieceMeasure
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro n _
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact Measure.dirac_apply' _ hB

open Classical in
theorem superposition_apply_schedule (ω : Space (I → I)) (hω : Good ω)
    {T : ℝ} {K : ℕ} (hTK : T < K) (B : Set (ℝ × (I → I)))
    (hB : MeasurableSet B) (hBT : B ⊆ Iic T ×ˢ Set.univ) :
    superposition ω B =
      ((schedule ω K).map (fun e ↦ if e ∈ B then (1 : ℝ≥0∞) else 0)).sum := by
  have he := congrArg (fun μ : Measure (ℝ × (I → I)) ↦ μ B)
    (restrict_eq_finitePart ω hω hTK)
  rw [Measure.restrict_apply hB,Measure.restrict_apply hB,
    inter_eq_left.mpr hBT] at he
  exact he.trans (finitePart_apply ω K B hB)

end
end MindFormal.A617Judgment.Episodes.Clock

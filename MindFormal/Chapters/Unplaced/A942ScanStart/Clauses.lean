import MindFormal.Run.A942ScanStart.Mean
import MindFormal.Run.GroupsWorld.CompleteNative
import MindFormal.Chapters.Unplaced.A939ScanIndex.Clauses
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A942ScanStart
noncomputable section
open Set MeasureTheory GroupsWorld MindFormal.A910SearchReturns MindFormal.A939ScanIndex
open scoped NNReal

universe u₁ u₃ u₄ u₅ u₆ u₇ u₈

/-- 11.9.2. A uniformly located target gives half the absent-trial slope. The universal on the item
acts' times alone, over ANY records, each run's pass at its own record slot and its own start: the
present run at rank K of an L-item list has its j-th item act at slot kP L K + j - 1 and time
τP L K + c + jΔ, the absent run at slot kA L + j - 1 and time τA L + c + jΔ (a record may open with
its pass; nothing is asked of acts before it). For L ≤ Lmax, if every present run accepts at its
K-th item and every absent run ends after its L-th, then the search times read from the records,
each from its own start (T - τ), average c + (L+1)Δ/2 over ranks 1,…,L (uniform rank is this
average, not a reset or replacement experiment), the absent search time is c + LΔ, and one added
item raises the average by half the rise of the absent time (Δ/2 against Δ). Instantiated for every
complete experiment (in particular every one with the zero floor only): runs given as members of
complete experiments on one ground, at any horizon and outcomes, each with its own slot and start.
The native case meeting the hypothesis: L910's admitted scan mind on its unreset calendar and event
of probability at least 1-48e^{-60000}, every branch on it, each run at slot 16 and start τ = 0,
with c = 450, Δ = 30, Lmax = 10. -/
@[clause "11.9" 2]
theorem result_11_9_2_L942 :
    (∀ {C : Type u₁} (recP : ℕ → ℕ → ℕ → ActionSlot C) (recA : ℕ → ℕ → ActionSlot C)
      (kP : ℕ → ℕ → ℕ) (kA : ℕ → ℕ) (τP : ℕ → ℕ → ℝ) (τA : ℕ → ℝ) (c Δ : ℝ) (a x : C) (Lmax : ℕ),
      (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
        ItemPass (recP L K) (kP L K) (τP L K + c) Δ K ∧ AcceptsAt (recP L K) (kP L K) a x K) →
      (∀ L, 1 ≤ L → L ≤ Lmax →
        ItemPass (recA L) (kA L) (τA L + c) Δ L ∧ EndsAfter (recA L) (kA L) x L) →
      ∃ Tp : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
        (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax → recP L K (kP L K + K - 1) = (Tp L K, Sum.inl a)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax → recA L (kA L + L - 1) = (A L, Sum.inl x)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax →
          (∑ k ∈ Finset.range L, (Tp L (k + 1) - τP L (k + 1))) / L = c + ((L : ℝ) + 1) * Δ / 2 ∧
          A L - τA L = c + L * Δ) ∧
        (∀ L, 1 ≤ L → L + 1 ≤ Lmax →
          (∑ k ∈ Finset.range (L + 1), (Tp (L + 1) (k + 1) - τP (L + 1) (k + 1))) / ((L + 1 : ℕ) : ℝ) -
            (∑ k ∈ Finset.range L, (Tp L (k + 1) - τP L (k + 1))) / L =
              ((A (L + 1) - τA (L + 1)) - (A L - τA L)) / 2)) ∧
    (∀ {Ω : Type u₃} {A : Type u₄} {J : Type u₅} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
      {N n : A → ℕ} {V : A → Type u₆} {Λ : A → Type u₇} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
      {hB : BrownianFiltration μ ℱ B}
      (Ep : ℕ → ℕ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
      (Ea : ℕ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
      (H : ℝ≥0) (ωp : ℕ → ℕ → Ω) (ωa : ℕ → Ω) (a : A) (kP : ℕ → ℕ → ℕ) (kA : ℕ → ℕ)
      (τP : ℕ → ℕ → ℝ) (τA : ℕ → ℝ) (c Δ : ℝ) (acc nxt : Fin (N a)) (Lmax : ℕ),
      (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
        ItemPass ((Ep L K).observed.records H (ωp L K) a false).val.val (kP L K) (τP L K + c) Δ K ∧
        AcceptsAt ((Ep L K).observed.records H (ωp L K) a false).val.val (kP L K) acc nxt K) →
      (∀ L, 1 ≤ L → L ≤ Lmax →
        ItemPass ((Ea L).observed.records H (ωa L) a false).val.val (kA L) (τA L + c) Δ L ∧
        EndsAfter ((Ea L).observed.records H (ωa L) a false).val.val (kA L) nxt L) →
      ∃ Tp : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
        (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
          ((Ep L K).observed.records H (ωp L K) a false).val.val (kP L K + K - 1) =
            (Tp L K, Sum.inl acc)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax →
          ((Ea L).observed.records H (ωa L) a false).val.val (kA L + L - 1) = (A L, Sum.inl nxt)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax →
          (∑ k ∈ Finset.range L, (Tp L (k + 1) - τP L (k + 1))) / L = c + ((L : ℝ) + 1) * Δ / 2 ∧
          A L - τA L = c + L * Δ) ∧
        (∀ L, 1 ≤ L → L + 1 ≤ Lmax →
          (∑ k ∈ Finset.range (L + 1), (Tp (L + 1) (k + 1) - τP (L + 1) (k + 1))) / ((L + 1 : ℕ) : ℝ) -
            (∑ k ∈ Finset.range L, (Tp L (k + 1) - τP L (k + 1))) / L =
              ((A (L + 1) - τA (L + 1)) - (A L - τA L)) / 2)) ∧
    (∀ {Ω : Type u₈} [MeasurableSpace Ω] (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24))
      [IsProbabilityMeasure D.μ] {ε : Fin 24 → ℝ}, ScanProtocol D ε →
      (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧ ∀ ω ∈ E,
        (∀ L K, 1 ≤ K → K ≤ L → L ≤ 10 →
          ItemPass (scanHist ((scanRun D L K).globalData ω)).val 16 (0 + 450) 30 K ∧
          AcceptsAt (scanHist ((scanRun D L K).globalData ω)).val 16 2 3 K) ∧
        (∀ L, 1 ≤ L → L ≤ 10 →
          ItemPass (scanHist ((scanRun D L (L + 1)).globalData ω)).val 16 (0 + 450) 30 L ∧
          EndsAfter (scanHist ((scanRun D L (L + 1)).globalData ω)).val 16 3 L)) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ hp ha ↦ own_start_mean hp ha,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp ha ↦ own_start_mean hp ha, fun D _ _ P ↦ ?_⟩
  obtain ⟨hc, E, hE, hp, hs⟩ := scan_index_pass D P
  rw [zero_add]
  exact ⟨hc, E, hE, hp, fun ω hω ↦ ⟨fun L K hK hKL hL ↦
      ⟨((hs ω hω L (by omega) hL).1 K hK hKL).1, ((hs ω hω L (by omega) hL).1 K hK hKL).2.1⟩,
    fun L hL1 hL ↦ ⟨((hs ω hω L hL1 hL).2 (L + 1) (by omega)).1,
      ((hs ω hω L hL1 hL).2 (L + 1) (by omega)).2.1⟩⟩⟩

end
end MindFormal.A942ScanStart

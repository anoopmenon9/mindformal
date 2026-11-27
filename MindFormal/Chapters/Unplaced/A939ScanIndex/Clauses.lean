import MindFormal.Run.A939ScanIndex.Times
import MindFormal.Run.GroupsWorld.CompleteNative
import MindFormal.Chapters.Unplaced.A926ScanCalendar.Clauses
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A939ScanIndex
noncomputable section
open Set MeasureTheory GroupsWorld MindFormal.A910SearchReturns MindFormal.A926ScanCalendar
open scoped NNReal

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

/-- The record slots of a scan run whose acts fall at 30k (k ≤ 26). -/
theorem scan_slots {G : PhysicalGlobalData 4 1 Unit Unit}
    (hcal : ∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i))
    (k : ℕ) (hk : k ≤ 26) : ∃ i, (scanHist G).val k = ((k : ℝ) * 30, Sum.inl i) := by
  obtain ⟨i, hi⟩ := hcal k hk
  exact ⟨i, scan_slot_some hi⟩

/-- Such a run passes m ≤ 10 items on its native record from c = 450 with Δ = 30: its j-th item
act is slot 16 + j - 1, the first at 480. -/
theorem scan_pass_of {G : PhysicalGlobalData 4 1 Unit Unit} {m : ℕ} (hm : m ≤ 10)
    (hcal : ∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i)) :
    ItemPass (scanHist G).val 16 450 30 m := by
  refine ⟨?_, fun j _ hj t i h ↦ ?_⟩
  · obtain ⟨i, hi⟩ := scan_slots hcal 16 (by norm_num)
    exact ⟨i, by rw [hi]; norm_num⟩
  · rw [show 16 + j - 1 = 15 + j by omega] at h
    obtain ⟨i0, hi0⟩ := scan_slots hcal (15 + j) (by omega)
    obtain ⟨i1, hi1⟩ := scan_slots hcal (16 + j) (by omega)
    rw [h] at hi0
    simp only [Prod.mk.injEq] at hi0
    refine ⟨i1, ?_⟩
    rw [hi1, hi0.1]
    congr 1
    push_cast; ring

/-- If its j-th item is shown on (420+30j, 450+30j], each item is shown on its whole cycle (ℓ = 0). -/
theorem scan_shown_of {G : PhysicalGlobalData 4 1 Unit Unit} {item : ℕ → Fin 4 → ℝ} {m : ℕ}
    (hm : m ≤ 10)
    (hcal : ∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i))
    (hin : ∀ j, 1 ≤ j → j ≤ m → ∀ s ∈ Ioc (420 + 30 * (j : ℝ)) (450 + 30 * j), G.input s = item j) :
    ItemsShown (scanHist G).val G.input 16 30 item m := by
  intro j h1 hj t i h
  rw [show 16 + j - 1 = 15 + j by omega] at h
  obtain ⟨i0, hi0⟩ := scan_slots hcal (15 + j) (by omega)
  rw [h] at hi0
  simp only [Prod.mk.injEq] at hi0
  refine ⟨0, le_rfl, by norm_num, fun s hs ↦ hin j h1 hj s ?_⟩
  rw [hi0.1] at hs
  push_cast at hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- L910's scan runs meet the hypothesis on their native records: on one event of probability at
least 1-48e^{-60000}, for every list length n ≤ 10, the run with its target at K passes its items
from c = 450 with Δ = 30 (k₀ = 16), item j shown on cycle j, and accepts at the K-th; an absent run
ends after the n-th. -/
theorem scan_index_pass {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)) [IsProbabilityMeasure D.μ]
    {ε : Fin 24 → ℝ} (P : ScanProtocol D ε) :
    (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧
      ∀ ω ∈ E, ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
        (∀ K : ℕ, 1 ≤ K → K ≤ n →
          ItemPass (scanHist ((scanRun D n K).globalData ω)).val 16 450 30 K ∧
          AcceptsAt (scanHist ((scanRun D n K).globalData ω)).val 16 2 3 K ∧
          ItemsShown (scanHist ((scanRun D n K).globalData ω)).val ((scanRun D n K).globalData ω).input
            16 30 (scanItem K) K) ∧
        (∀ K : ℕ, n < K →
          ItemPass (scanHist ((scanRun D n K).globalData ω)).val 16 450 30 n ∧
          EndsAfter (scanHist ((scanRun D n K).globalData ω)).val 16 3 n ∧
          ItemsShown (scanHist ((scanRun D n K).globalData ω)).val ((scanRun D n K).globalData ω).input
            16 30 (fun _ ↦ dOnly) n) := by
  obtain ⟨hc, E, hE, hp, hs⟩ := scan_native D P
  refine ⟨hc, E, hE, hp, fun ω hω n hn1 hn10 ↦ ⟨fun K hK1 hKn ↦ ?_, fun K hnK ↦ ?_⟩⟩
  · obtain ⟨-, -, c3, -, -, c6, c7, c8, c9, -⟩ := (hs ω hω n hn1 hn10).1 K hK1 hKn
    have hK10 : (K : ℝ) ≤ 10 := by exact_mod_cast hKn.trans hn10
    refine ⟨scan_pass_of (by omega) c3, fun j _ hj t i h ↦ ?_,
      scan_shown_of (by omega) c3 fun j h1 hj s hs ↦ ?_⟩
    · rw [show 16 + j - 1 = 15 + j by omega] at h
      rcases lt_or_eq_of_le hj with hlt | rfl
      · rw [scan_slot_some (c6 j hlt)] at h
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        rw [ite_eq_left hlt, h.2]
      · rw [scan_slot_some c7] at h
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        rw [ite_eq_right (lt_irrefl _), h.2]
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
        have hjK : (j : ℝ) + 1 ≤ K := by exact_mod_cast hlt
        rw [c8 s ⟨by linarith [hs.1], by linarith [hs.2]⟩, scanItem, ite_eq_right (Nat.ne_of_lt hlt)]
      · rw [c9 s hs, scanItem, ite_eq_left rfl]
  · obtain ⟨-, -, c3, -, -, c6, c7, -⟩ := (hs ω hω n hn1 hn10).2 K hnK
    refine ⟨scan_pass_of hn10 c3, fun j _ hj t i h ↦ ?_, scan_shown_of hn10 c3 fun j h1 hj s hs ↦ ?_⟩
    · rw [show 16 + j - 1 = 15 + j by omega, scan_slot_some (c6 j hj)] at h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact h.2.symm
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
      exact c7 s ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- 11.9.1. A mind that inspects each item once at a common native cycle time has linear search
time. The universal on the item acts' times alone, over ANY record of timed action slots: if the
j-th item act (slot k₀ + j - 1, so k₀ = 0 is a record that opens with the pass) is an act, the
first at c + Δ for a number c (the first-presentation offset absorbed into c) and successive item
acts Δ apart, then a pass accepting at the K-th item has its next acts at c + jΔ and its accept at
c + KΔ, and a pass ending after the n-th item has its item acts at c + jΔ and ends at c + nΔ. If,
further, item j is shown on a final part of cycle j (a blank may precede it) on an input path, the
accepted item is item K and every item of an ended pass is read once. Instantiated for every
complete experiment (in particular every one with the zero floor only, the printed scope), on any
member's action record and input at any horizon and outcome. The native case meeting the
hypothesis: L910's admitted scan mind, on its native record (k₀ = 16), on one event of probability
at least 1-48e^{-60000}, for every list length n ≤ 10, with c = 450 and Δ = 30. -/
@[clause "11.9" 1]
theorem result_11_9_1_L939 :
    (∀ {C : Type u₁} {X : Type u₂} (rec : ℕ → ActionSlot C) (u : ℝ → X) (k₀ : ℕ) (c Δ : ℝ)
      (item : ℕ → X) (a x : C) (K : ℕ),
      ItemPass rec k₀ c Δ K → 1 ≤ K → AcceptsAt rec k₀ a x K →
        (∀ j, 1 ≤ j → j < K → rec (k₀ + j - 1) = (c + j * Δ, Sum.inl x)) ∧
        rec (k₀ + K - 1) = (c + K * Δ, Sum.inl a) ∧
        (ItemsShown rec u k₀ Δ item K →
          ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (c + K * Δ - Δ + ℓ) (c + K * Δ), u s = item K)) ∧
    (∀ {C : Type u₁} {X : Type u₂} (rec : ℕ → ActionSlot C) (u : ℝ → X) (k₀ : ℕ) (c Δ : ℝ)
      (item : ℕ → X) (x : C) (L : ℕ),
      ItemPass rec k₀ c Δ L → EndsAfter rec k₀ x L →
        (∀ j, 1 ≤ j → j ≤ L → rec (k₀ + j - 1) = (c + j * Δ, Sum.inl x)) ∧
        (ItemsShown rec u k₀ Δ item L → ∀ j, 1 ≤ j → j ≤ L →
          ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (c + j * Δ - Δ + ℓ) (c + j * Δ), u s = item j)) ∧
    (∀ {Ω : Type u₃} {A : Type u₄} {J : Type u₅} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
      {N n : A → ℕ} {V : A → Type u₆} {Λ : A → Type u₇} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
      {hB : BrownianFiltration μ ℱ B}
      (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (H : ℝ≥0) (ω : Ω)
      (a : A) (k₀ : ℕ) (c Δ : ℝ) (item : ℕ → Fin (N a) → ℝ) (acc nxt : Fin (N a)) (K L : ℕ),
      (ItemPass (E.observed.records H ω a false).val.val k₀ c Δ K → 1 ≤ K →
        AcceptsAt (E.observed.records H ω a false).val.val k₀ acc nxt K →
        (∀ j, 1 ≤ j → j < K →
          (E.observed.records H ω a false).val.val (k₀ + j - 1) = (c + j * Δ, Sum.inl nxt)) ∧
        (E.observed.records H ω a false).val.val (k₀ + K - 1) = (c + K * Δ, Sum.inl acc) ∧
        (ItemsShown (E.observed.records H ω a false).val.val (fun s ↦ E.observed.input s.toNNReal ω a)
            k₀ Δ item K →
          ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (c + K * Δ - Δ + ℓ) (c + K * Δ),
            E.observed.input s.toNNReal ω a = item K)) ∧
      (ItemPass (E.observed.records H ω a false).val.val k₀ c Δ L →
        EndsAfter (E.observed.records H ω a false).val.val k₀ nxt L →
        (∀ j, 1 ≤ j → j ≤ L →
          (E.observed.records H ω a false).val.val (k₀ + j - 1) = (c + j * Δ, Sum.inl nxt)) ∧
        (ItemsShown (E.observed.records H ω a false).val.val (fun s ↦ E.observed.input s.toNNReal ω a)
            k₀ Δ item L → ∀ j, 1 ≤ j → j ≤ L →
          ∃ ℓ, 0 ≤ ℓ ∧ ℓ < Δ ∧ ∀ s ∈ Ioc (c + j * Δ - Δ + ℓ) (c + j * Δ),
            E.observed.input s.toNNReal ω a = item j))) ∧
    (∀ {Ω : Type u₈} [MeasurableSpace Ω] (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24))
      [IsProbabilityMeasure D.μ] {ε : Fin 24 → ℝ}, ScanProtocol D ε →
      (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧
        ∀ ω ∈ E, ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
          (∀ K : ℕ, 1 ≤ K → K ≤ n →
            ItemPass (scanHist ((scanRun D n K).globalData ω)).val 16 450 30 K ∧
            AcceptsAt (scanHist ((scanRun D n K).globalData ω)).val 16 2 3 K ∧
            ItemsShown (scanHist ((scanRun D n K).globalData ω)).val ((scanRun D n K).globalData ω).input
              16 30 (scanItem K) K) ∧
          (∀ K : ℕ, n < K →
            ItemPass (scanHist ((scanRun D n K).globalData ω)).val 16 450 30 n ∧
            EndsAfter (scanHist ((scanRun D n K).globalData ω)).val 16 3 n ∧
            ItemsShown (scanHist ((scanRun D n K).globalData ω)).val ((scanRun D n K).globalData ω).input
              16 30 (fun _ ↦ dOnly) n)) :=
  ⟨fun _ _ _ _ _ _ _ _ _ P hK hl ↦ accept_times P hK hl,
    fun _ _ _ _ _ _ _ _ P hl ↦ end_times P hl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨fun P hK hl ↦ accept_times P hK hl, fun P hl ↦ end_times P hl⟩,
    fun D _ _ P ↦ scan_index_pass D P⟩

/-- 11.9.2. A uniformly located target gives half the absent-trial slope. The universal on the item
acts' times alone, over ANY records (the j-th item act at slot k₀ + j - 1, so a record may open with
the pass and rank 1 counts): for list lengths L ≤ Lmax, passes at every rank K accepting at the K-th
item and passes ending after the L-th, all with the same c and Δ: the accept times read from the
records average c + (L+1)Δ/2 over ranks 1,…,L (uniform rank is this average, not a reset or
replacement experiment), the end falls at c + LΔ, and one added item raises the average by half the
rise of the end (Δ/2 against Δ). Instantiated for every complete experiment (in particular every one
with the zero floor only): runs given as members of complete experiments on one ground, at any
horizon and outcomes. The native case meeting the hypothesis: L910's admitted scan mind on the same
unreset calendar and event of probability at least 1-48e^{-60000}, every branch on it, with c = 450,
Δ = 30, Lmax = 10. -/
@[clause "11.9" 2]
theorem result_11_9_2_L939 :
    (∀ {C : Type u₁} (recP : ℕ → ℕ → ℕ → ActionSlot C) (recA : ℕ → ℕ → ActionSlot C)
      (k₀ : ℕ) (c Δ : ℝ) (a x : C) (Lmax : ℕ),
      (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax → ItemPass (recP L K) k₀ c Δ K ∧ AcceptsAt (recP L K) k₀ a x K) →
      (∀ L, 1 ≤ L → L ≤ Lmax → ItemPass (recA L) k₀ c Δ L ∧ EndsAfter (recA L) k₀ x L) →
      ∃ Tp : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
        (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax → recP L K (k₀ + K - 1) = (Tp L K, Sum.inl a)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax → recA L (k₀ + L - 1) = (A L, Sum.inl x)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax →
          (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = c + ((L : ℝ) + 1) * Δ / 2 ∧ A L = c + L * Δ) ∧
        (∀ L, 1 ≤ L → L + 1 ≤ Lmax →
          (∑ k ∈ Finset.range (L + 1), Tp (L + 1) (k + 1)) / ((L + 1 : ℕ) : ℝ) -
            (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = (A (L + 1) - A L) / 2)) ∧
    (∀ {Ω : Type u₃} {A : Type u₄} {J : Type u₅} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
      {N n : A → ℕ} {V : A → Type u₆} {Λ : A → Type u₇} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
      {hB : BrownianFiltration μ ℱ B}
      (Ep : ℕ → ℕ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
      (Ea : ℕ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
      (H : ℝ≥0) (ωp : ℕ → ℕ → Ω) (ωa : ℕ → Ω) (a : A) (k₀ : ℕ) (c Δ : ℝ) (acc nxt : Fin (N a))
      (Lmax : ℕ),
      (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
        ItemPass ((Ep L K).observed.records H (ωp L K) a false).val.val k₀ c Δ K ∧
        AcceptsAt ((Ep L K).observed.records H (ωp L K) a false).val.val k₀ acc nxt K) →
      (∀ L, 1 ≤ L → L ≤ Lmax →
        ItemPass ((Ea L).observed.records H (ωa L) a false).val.val k₀ c Δ L ∧
        EndsAfter ((Ea L).observed.records H (ωa L) a false).val.val k₀ nxt L) →
      ∃ Tp : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
        (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
          ((Ep L K).observed.records H (ωp L K) a false).val.val (k₀ + K - 1) = (Tp L K, Sum.inl acc)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax →
          ((Ea L).observed.records H (ωa L) a false).val.val (k₀ + L - 1) = (A L, Sum.inl nxt)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax →
          (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = c + ((L : ℝ) + 1) * Δ / 2 ∧ A L = c + L * Δ) ∧
        (∀ L, 1 ≤ L → L + 1 ≤ Lmax →
          (∑ k ∈ Finset.range (L + 1), Tp (L + 1) (k + 1)) / ((L + 1 : ℕ) : ℝ) -
            (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = (A (L + 1) - A L) / 2)) ∧
    (∀ {Ω : Type u₈} [MeasurableSpace Ω] (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24))
      [IsProbabilityMeasure D.μ] {ε : Fin 24 → ℝ}, ScanProtocol D ε →
      (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧ ∀ ω ∈ E,
        (∀ L K, 1 ≤ K → K ≤ L → L ≤ 10 →
          ItemPass (scanHist ((scanRun D L K).globalData ω)).val 16 450 30 K ∧
          AcceptsAt (scanHist ((scanRun D L K).globalData ω)).val 16 2 3 K) ∧
        (∀ L, 1 ≤ L → L ≤ 10 →
          ItemPass (scanHist ((scanRun D L (L + 1)).globalData ω)).val 16 450 30 L ∧
          EndsAfter (scanHist ((scanRun D L (L + 1)).globalData ω)).val 16 3 L)) := by
  refine ⟨fun _ _ _ _ _ _ _ _ hp ha ↦ rank_mean hp ha,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hp ha ↦ rank_mean hp ha, fun D _ _ P ↦ ?_⟩
  obtain ⟨hc, E, hE, hp, hs⟩ := scan_index_pass D P
  exact ⟨hc, E, hE, hp, fun ω hω ↦ ⟨fun L K hK hKL hL ↦
      ⟨((hs ω hω L (by omega) hL).1 K hK hKL).1, ((hs ω hω L (by omega) hL).1 K hK hKL).2.1⟩,
    fun L hL1 hL ↦ ⟨((hs ω hω L hL1 hL).2 (L + 1) (by omega)).1,
      ((hs ω hω L hL1 hL).2 (L + 1) (by omega)).2.1⟩⟩⟩

end
end MindFormal.A939ScanIndex

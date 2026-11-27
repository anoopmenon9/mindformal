import MindFormal.Run.A926ScanCalendar.Record
import MindFormal.Chapters.Unplaced.A910SearchReturns.Scan
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A926ScanCalendar
noncomputable section
open Set MeasureTheory MindFormal.A881CalibratedScan MindFormal.A910SearchReturns

universe u v w

/-- The scan list with its target at K: item K is the target feature, every other item the distractor. -/
def scanItem (K j : ℕ) : Fin 4 → ℝ := if j = K then fOnly else dOnly

/-- A scan run whose acts fall at 30k (k ≤ 26) and whose j-th item is shown on (420+30j, 450+30j]
makes one pass from c = 450 with Δ = 30, starting at its act 15. -/
theorem one_pass_of {G : PhysicalGlobalData 4 1 Unit Unit} {item : ℕ → Fin 4 → ℝ} {m : ℕ}
    (hm : m ≤ 10)
    (hcal : ∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i))
    (hin : ∀ j, 1 ≤ j → j ≤ m → ∀ s ∈ Ioc (420 + 30 * (j : ℝ)) (450 + 30 * j), G.input s = item j) :
    OnePass G 780 15 450 30 item m := by
  refine ⟨?_, fun j hj t i h ↦ ?_, fun j h1 hj t t' i i' h h' s hs ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hcal 15 (by norm_num)
    exact ⟨i, by rw [hi]; norm_num⟩
  · obtain ⟨i0, hi0⟩ := hcal (15 + j) (by omega)
    obtain ⟨i1, hi1⟩ := hcal (15 + j + 1) (by omega)
    rw [h] at hi0
    simp only [Option.some.injEq, Prod.mk.injEq] at hi0
    refine ⟨i1, ?_⟩
    rw [hi1, hi0.1]
    congr 2
    push_cast; ring
  · obtain ⟨i0, hi0⟩ := hcal (15 + j - 1) (by omega)
    obtain ⟨i1, hi1⟩ := hcal (15 + j) (by omega)
    rw [h] at hi0; rw [h'] at hi1
    simp only [Option.some.injEq, Prod.mk.injEq] at hi0 hi1
    rw [hi0.1, hi1.1] at hs
    have e : ((15 + j - 1 : ℕ) : ℝ) = 14 + j := by
      rw [Nat.cast_sub (by omega : 1 ≤ 15 + j)]; push_cast; ring
    rw [e] at hs
    push_cast at hs
    exact hin j h1 hj s ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- L910's scan runs meet the one-pass hypothesis natively: on one event of probability at least
1-48e^{-60000}, for every list length n ≤ 10, the run with its target at K makes one pass from
c = 450 with Δ = 30 and accepts at the K-th act, and an absent run ends after the n-th. -/
theorem scan_meets {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)) [IsProbabilityMeasure D.μ]
    {ε : Fin 24 → ℝ} (P : ScanProtocol D ε) :
    (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧
      ∀ ω ∈ E, ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
        (∀ K : ℕ, 1 ≤ K → K ≤ n →
          OnePass ((scanRun D n K).globalData ω) 780 15 450 30 (scanItem K) K ∧
          AcceptsAt ((scanRun D n K).globalData ω) 780 15 2 3 K) ∧
        (∀ K : ℕ, n < K →
          OnePass ((scanRun D n K).globalData ω) 780 15 450 30 (fun _ ↦ dOnly) n ∧
          EndsAfter ((scanRun D n K).globalData ω) 780 15 3 n) := by
  obtain ⟨hc, E, hE, hp, hs⟩ := scan_native D P
  refine ⟨hc, E, hE, hp, fun ω hω n hn1 hn10 ↦ ⟨fun K hK1 hKn ↦ ?_, fun K hnK ↦ ?_⟩⟩
  · obtain ⟨-, -, c3, -, -, c6, c7, c8, c9, -⟩ := (hs ω hω n hn1 hn10).1 K hK1 hKn
    have hK10 : (K : ℝ) ≤ 10 := by exact_mod_cast hKn.trans hn10
    refine ⟨one_pass_of (by omega) c3 fun j h1 hj s hs ↦ ?_, fun j _ hj t i h ↦ ?_⟩
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
        have hjK : (j : ℝ) + 1 ≤ K := by exact_mod_cast hlt
        rw [c8 s ⟨by linarith [hs.1], by linarith [hs.2]⟩, scanItem, ite_eq_right (Nat.ne_of_lt hlt)]
      · rw [c9 s hs, scanItem, ite_eq_left rfl]
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · rw [c6 j hlt] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [ite_eq_left hlt, h.2]
      · rw [c7] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [ite_eq_right (lt_irrefl _), h.2]
  · obtain ⟨-, -, c3, -, -, c6, c7, -⟩ := (hs ω hω n hn1 hn10).2 K hnK
    refine ⟨one_pass_of hn10 c3 fun j h1 hj s hs ↦ ?_, fun j _ hj t i h ↦ ?_⟩
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
      exact c7 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [c6 j hj] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm

/-- 11.9.1. A mind that inspects each item once at a common native cycle time has linear search
time. The universal, for EVERY run of every admitted mind (any contents, any coefficients, any
world) and every outcome: if the acts of its V record from index k₀ start at c and are Δ apart, and
the item shown since each act is the one the next act reads (one shown item per act), then a pass
that accepts at the K-th act has its next acts at c + jΔ, its accept at c + KΔ, and the accepted
item is item K, shown for the K-th cycle; and a pass that ends after the n-th act (next acts only)
reads every item once, the j-th at c + jΔ, and ends at c + nΔ. The native case meeting the
hypothesis: L910's admitted scan mind, on one event of probability at least 1-48e^{-60000}, for
every list length n ≤ 10, from c = 450 with Δ = 30 (its action pause), accepting at the K-th act
when the target is K-th and ending after the n-th when it is absent. -/
@[clause "11.9" 1]
theorem result_11_9_1_L926 :
    (∀ {N n : ℕ} {T : Type u} {Λ : Type v} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
      (H : ℝ) (k₀ : ℕ) (c Δ : ℝ) (item : ℕ → Fin N → ℝ) (a x : Fin N) (K : ℕ),
      OnePass G H k₀ c Δ item K → 1 ≤ K → AcceptsAt G H k₀ a x K →
        (∀ j, 1 ≤ j → j < K → ((G.native H false).search (k₀ + j)).event = some (c + j * Δ, x)) ∧
        ((G.native H false).search (k₀ + K)).event = some (c + K * Δ, a) ∧
        ∀ s ∈ Ioc (c + ((K : ℝ) - 1) * Δ) (c + K * Δ), G.input s = item K) ∧
    (∀ {N n : ℕ} {T : Type u} {Λ : Type v} [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
      (H : ℝ) (k₀ : ℕ) (c Δ : ℝ) (item : ℕ → Fin N → ℝ) (x : Fin N) (L : ℕ),
      OnePass G H k₀ c Δ item L → EndsAfter G H k₀ x L →
        ∀ j, 1 ≤ j → j ≤ L → ((G.native H false).search (k₀ + j)).event = some (c + j * Δ, x) ∧
          ∀ s ∈ Ioc (c + ((j : ℝ) - 1) * Δ) (c + j * Δ), G.input s = item j) ∧
    (∀ {Ω : Type w} [MeasurableSpace Ω] (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24))
      [IsProbabilityMeasure D.μ] {ε : Fin 24 → ℝ}, ScanProtocol D ε →
      (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧
        ∀ ω ∈ E, ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
          (∀ K : ℕ, 1 ≤ K → K ≤ n →
            OnePass ((scanRun D n K).globalData ω) 780 15 450 30 (scanItem K) K ∧
            AcceptsAt ((scanRun D n K).globalData ω) 780 15 2 3 K) ∧
          (∀ K : ℕ, n < K →
            OnePass ((scanRun D n K).globalData ω) 780 15 450 30 (fun _ ↦ dOnly) n ∧
            EndsAfter ((scanRun D n K).globalData ω) 780 15 3 n)) :=
  ⟨fun _ _ _ _ _ _ _ _ _ P hK hl ↦ accept_calendar P hK hl,
    fun _ _ _ _ _ _ _ _ P hl ↦ end_calendar P hl, fun D _ _ P ↦ scan_meets D P⟩

/-- 11.9.2. A uniformly located target gives half the absent-trial slope. The universal, for EVERY
admitted mind and every outcome: for list lengths L ≤ Lmax, runs at every rank K whose records make
one pass from c, Δ apart, accepting at the K-th act, and runs whose records make one pass ending
after the L-th: the accept times read from the records average c + (L+1)Δ/2 over the ranks
1,…,L (uniform rank is this average, not a reset or replacement experiment), the end falls at
c + LΔ, and one added item raises the average by half the rise of the end (Δ/2 against Δ). The
native case meeting the hypothesis: L910's admitted scan mind on the same unreset calendar and the
same event of probability at least 1-48e^{-60000}, every branch on it, with c = 450, Δ = 30,
Lmax = 10. -/
@[clause "11.9" 2]
theorem result_11_9_2_L926 :
    (∀ {N n : ℕ} {T : Type u} {Λ : Type v} [Fintype T] [Fintype Λ]
      (Gp : ℕ → ℕ → PhysicalGlobalData N n T Λ) (Ga : ℕ → PhysicalGlobalData N n T Λ)
      (H : ℝ) (k₀ : ℕ) (c Δ : ℝ) (a x : Fin N) (itemP : ℕ → ℕ → ℕ → Fin N → ℝ)
      (itemA : ℕ → ℕ → Fin N → ℝ) (Lmax : ℕ),
      (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
        OnePass (Gp L K) H k₀ c Δ (itemP L K) K ∧ AcceptsAt (Gp L K) H k₀ a x K) →
      (∀ L, 1 ≤ L → L ≤ Lmax → OnePass (Ga L) H k₀ c Δ (itemA L) L ∧ EndsAfter (Ga L) H k₀ x L) →
      ∃ Tp : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
        (∀ L K, 1 ≤ K → K ≤ L → L ≤ Lmax →
          (((Gp L K).native H false).search (k₀ + K)).event = some (Tp L K, a)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax → (((Ga L).native H false).search (k₀ + L)).event = some (A L, x)) ∧
        (∀ L, 1 ≤ L → L ≤ Lmax →
          (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = c + ((L : ℝ) + 1) * Δ / 2 ∧ A L = c + L * Δ) ∧
        (∀ L, 1 ≤ L → L + 1 ≤ Lmax →
          (∑ k ∈ Finset.range (L + 1), Tp (L + 1) (k + 1)) / ((L + 1 : ℕ) : ℝ) -
            (∑ k ∈ Finset.range L, Tp L (k + 1)) / L = (A (L + 1) - A L) / 2)) ∧
    (∀ {Ω : Type w} [MeasurableSpace Ω] (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24))
      [IsProbabilityMeasure D.μ] {ε : Fin 24 → ℝ}, ScanProtocol D ε →
      (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧ ∀ ω ∈ E,
        (∀ L K, 1 ≤ K → K ≤ L → L ≤ 10 →
          OnePass ((scanRun D L K).globalData ω) 780 15 450 30 (scanItem K) K ∧
          AcceptsAt ((scanRun D L K).globalData ω) 780 15 2 3 K) ∧
        (∀ L, 1 ≤ L → L ≤ 10 →
          OnePass ((scanRun D L (L + 1)).globalData ω) 780 15 450 30 (fun _ ↦ dOnly) L ∧
          EndsAfter ((scanRun D L (L + 1)).globalData ω) 780 15 3 L)) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ hp ha ↦ rank_mean hp ha, fun D _ _ P ↦ ?_⟩
  obtain ⟨hc, E, hE, hp, hs⟩ := scan_meets D P
  exact ⟨hc, E, hE, hp, fun ω hω ↦ ⟨fun L K hK hKL hL ↦ (hs ω hω L (by omega) hL).1 K hK hKL,
    fun L hL1 hL ↦ (hs ω hω L hL1 hL).2 (L + 1) (by omega)⟩⟩

end
end MindFormal.A926ScanCalendar

import MindFormal.Example.A910SearchReturns.ScanNative
import MindFormal.Tools.A881CalibratedScan.SerialCalendar
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot MindFormal.A881CalibratedScan

/-- The native cycle's calendar from 450 is the nominal serial calendar with c = 450, Δ = 30. -/
theorem scan_calendar (k : ℕ) : 450 + 30 * (k : ℝ) = calendarTime 450 (fun _ ↦ 30) k := by
  rw [calendar_constant 450 30 (fun _ ↦ 30) k (fun _ _ ↦ rfl)]; ring

/-- The present and absent runs of every list length n ≤ 10 on one event. -/
theorem scan_native {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)) [IsProbabilityMeasure D.μ]
    {ε : Fin 24 → ℝ} (P : ScanProtocol D ε) :
    (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧
      ∀ ω ∈ E, ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
        (∀ K : ℕ, 1 ≤ K → K ≤ n → let G := (scanRun D n K).globalData ω
          (∀ t, G.driver t = D.driver.path t ω) ∧ G.state 0 = 0 ∧
          (∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i)) ∧
          (∀ k : ℕ, 26 < k → ((G.native 780 false).search k).event = none) ∧
          (∀ k : ℕ, ((G.native 780 true).search k).event = none) ∧
          (∀ j : ℕ, j < K → ((G.native 780 false).search (15 + j)).event =
            some (calendarTime 450 (fun _ ↦ 30) j, 3)) ∧
          ((G.native 780 false).search (15 + K)).event = some (calendarTime 450 (fun _ ↦ 30) K, 2) ∧
          (∀ s ∈ Icc (440 : ℝ) (420 + 30 * K), G.input s = dOnly) ∧
          (∀ s ∈ Ioc (420 + 30 * (K : ℝ)) (450 + 30 * K), G.input s = fOnly) ∧
          (∀ s ∈ Ioc (450 + 30 * (K : ℝ)) 780, G.input s = 0)) ∧
        (∀ K : ℕ, n < K → let G := (scanRun D n K).globalData ω
          (∀ t, G.driver t = D.driver.path t ω) ∧ G.state 0 = 0 ∧
          (∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i)) ∧
          (∀ k : ℕ, 26 < k → ((G.native 780 false).search k).event = none) ∧
          (∀ k : ℕ, ((G.native 780 true).search k).event = none) ∧
          (∀ j : ℕ, j ≤ n → ((G.native 780 false).search (15 + j)).event =
            some (calendarTime 450 (fun _ ↦ 30) j, 3)) ∧
          (∀ s ∈ Icc (440 : ℝ) (450 + 30 * n), G.input s = dOnly) ∧
          (∀ s ∈ Ioc (450 + 30 * (n : ℝ)) 780, G.input s = 0)) := by
  obtain ⟨E, hE, hp, hs⟩ := scan_event D P
  refine ⟨P.complete_run, E, hE, hp, fun ω hω n hn1 hn10 ↦ ⟨fun K hK1 hKn ↦ ?_, fun K hnK ↦ ?_⟩⟩
  · obtain ⟨hdr, S, hnz⟩ := hs ω hω n K
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := S.present_run hnz le_rfl hK1 hKn (by omega)
    refine ⟨hdr, S.start, c1, c2, c3, fun j hj ↦ ?_, ?_, c6, c7, c8⟩
    · rw [c4 j hj, scan_calendar]
    · rw [c5, scan_calendar]
  · obtain ⟨hdr, S, hnz⟩ := hs ω hω n K
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := S.absent_run hnz le_rfl hnK hn10
    exact ⟨hdr, S.start, c1, c2, c3, fun j hj ↦ by rw [c4 j hj, scan_calendar], c5, c6⟩

/-- 11.9.1. At the calibrated corner, a mind that inspects each item once at
a common native cycle time has linear search time. The admitted instance:
four contents (the target feature 0, the distractor feature 1, the accept
act 2, the next act 3), twenty-four original independent sources with
constant amplitudes ε_j ∈ (0,10⁻¹²], every activity, relation and value
coordinate its own, started empty; Y = O = x, attention bar 1, action bar 0,
the acts 2 and 3 the outputs, action pause 30. The world trains the target
feature with the accept act before 200 and the distractor feature with the
next act on [240,440), then shows the distractor feature as the ready cue
and, after each act from 450, the next item of an n-item list (n ≤ 10)
whose K-th item is the target; an accept act or the n-th next act closes
the list. Every run reads its OWN strict-past record, unreset, with full
II, III and both clocks live. On one measurable event of probability at
least 1-48e^{-60000} (every innovation within 10⁻⁸ through 780), in every
run the acts fall exactly at 30k (k ≤ 26) and none later, and no focus
event occurs. With the target present at K, the acts at 450,…,420+30K are
next acts, each shown item read exactly once, and the act at
T_K = calendarTime 450 Δ K = 450 + 30K, i.e. c + KΔ with c = 450 and the
native cycle Δ = 30, is the accept act, after which the list is closed.
With the target absent, the n+1 acts at 450,…,450+30n are next acts and the
list closes after the last, at c + nΔ. -/
@[clause "11.9" 1]
theorem result_11_9_1_L910 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)) [IsProbabilityMeasure D.μ]
    {ε : Fin 24 → ℝ} (P : ScanProtocol D ε) :
    (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧
      ∀ ω ∈ E, ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
        (∀ K : ℕ, 1 ≤ K → K ≤ n → let G := (scanRun D n K).globalData ω
          (∀ t, G.driver t = D.driver.path t ω) ∧ G.state 0 = 0 ∧
          (∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i)) ∧
          (∀ k : ℕ, 26 < k → ((G.native 780 false).search k).event = none) ∧
          (∀ k : ℕ, ((G.native 780 true).search k).event = none) ∧
          (∀ j : ℕ, j < K → ((G.native 780 false).search (15 + j)).event =
            some (calendarTime 450 (fun _ ↦ 30) j, 3)) ∧
          ((G.native 780 false).search (15 + K)).event = some (calendarTime 450 (fun _ ↦ 30) K, 2) ∧
          calendarTime 450 (fun _ ↦ 30) K = 450 + K * 30 ∧
          (∀ s ∈ Icc (440 : ℝ) (420 + 30 * K), G.input s = dOnly) ∧
          (∀ s ∈ Ioc (420 + 30 * (K : ℝ)) (450 + 30 * K), G.input s = fOnly) ∧
          (∀ s ∈ Ioc (450 + 30 * (K : ℝ)) 780, G.input s = 0)) ∧
        (∀ K : ℕ, n < K → let G := (scanRun D n K).globalData ω
          (∀ t, G.driver t = D.driver.path t ω) ∧ G.state 0 = 0 ∧
          (∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i)) ∧
          (∀ k : ℕ, 26 < k → ((G.native 780 false).search k).event = none) ∧
          (∀ k : ℕ, ((G.native 780 true).search k).event = none) ∧
          (∀ j : ℕ, j ≤ n → ((G.native 780 false).search (15 + j)).event =
            some (calendarTime 450 (fun _ ↦ 30) j, 3)) ∧
          calendarTime 450 (fun _ ↦ 30) n = 450 + n * 30 ∧
          (∀ s ∈ Icc (440 : ℝ) (450 + 30 * n), G.input s = dOnly) ∧
          (∀ s ∈ Ioc (450 + 30 * (n : ℝ)) 780, G.input s = 0)) := by
  obtain ⟨hc, E, hE, hp, hs⟩ := scan_native D P
  refine ⟨hc, E, hE, hp, fun ω hω n hn1 hn10 ↦ ⟨fun K hK1 hKn ↦ ?_, fun K hnK ↦ ?_⟩⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := (hs ω hω n hn1 hn10).1 K hK1 hKn
    exact ⟨c1, c2, c3, c4, c5, c6, c7,
      calendar_constant 450 30 (fun _ ↦ 30) K (fun _ _ ↦ rfl), c8, c9, c10⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := (hs ω hω n hn1 hn10).2 K hnK
    exact ⟨c1, c2, c3, c4, c5, c6,
      calendar_constant 450 30 (fun _ ↦ 30) n (fun _ _ ↦ rfl), c7, c8⟩

/-- 11.9.2. A uniformly located target gives half the absent-trial slope, on
the SAME unreset native calendar as 11.9.1 (same instance, same runs, same
event). For every list length n ≤ 10, T n K is the time of the accept act
recorded in the run with the target at K, every earlier act from 450 being
a next act, and A n is the time of the last next act of the absent run,
after which the list is closed. Uniform rank is the stated average over
K = 1,…,n (no reset, memory erasure or replacement experiment): the mean
present time is c + (n+1)Δ/2 and the absent time c + nΔ, with c = 450 and
the native cycle Δ = 30; so each added item raises the mean present time by
Δ/2, half the absent rise Δ. All n(n+1) branches (every target position and
the absent run, every n ≤ 10) live on the one event, so the union of every
branch's failure is at most 48e^{-60000}. -/
@[clause "11.9" 2]
theorem result_11_9_2_L910 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)) [IsProbabilityMeasure D.μ]
    {ε : Fin 24 → ℝ} (P : ScanProtocol D ε) :
    (∀ n K : ℕ, (scanRun D n K).EvaluatedCompleteRun) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧
      ∀ ω ∈ E, ∃ T : ℕ → ℕ → ℝ, ∃ A : ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → n ≤ 10 →
          (∀ K : ℕ, 1 ≤ K → K ≤ n → let G := (scanRun D n K).globalData ω
            (∀ j : ℕ, j < K → ((G.native 780 false).search (15 + j)).event =
              some (calendarTime 450 (fun _ ↦ 30) j, 3)) ∧
            ((G.native 780 false).search (15 + K)).event = some (T n K, 2)) ∧
          (∀ K : ℕ, n < K → let G := (scanRun D n K).globalData ω
            (∀ j : ℕ, j < n → ((G.native 780 false).search (15 + j)).event =
              some (calendarTime 450 (fun _ ↦ 30) j, 3)) ∧
            ((G.native 780 false).search (15 + n)).event = some (A n, 3) ∧
            (∀ s ∈ Ioc (A n) 780, G.input s = 0)) ∧
          (∑ k ∈ Finset.range n, T n (k + 1)) / n = 450 + ((n : ℝ) + 1) * 30 / 2 ∧
          A n = 450 + n * 30) ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ 9 →
          (∑ k ∈ Finset.range (n + 1), T (n + 1) (k + 1)) / ((n + 1 : ℕ) : ℝ) -
            (∑ k ∈ Finset.range n, T n (k + 1)) / n = (A (n + 1) - A n) / 2) := by
  obtain ⟨hc, E, hE, hp, hs⟩ := scan_native D P
  have hmean (n : ℕ) (hn : 1 ≤ n) := uniform_calendar_mean 450 30 (fun _ ↦ 30) n (by omega)
    (fun _ _ ↦ rfl)
  refine ⟨hc, E, hE, hp, fun ω hω ↦ ⟨fun _ K ↦ calendarTime 450 (fun _ ↦ 30) K,
    fun n ↦ calendarTime 450 (fun _ ↦ 30) n, fun n hn1 hn10 ↦ ⟨fun K hK1 hKn ↦ ?_, fun K hnK ↦ ?_,
      (hmean n hn1).1, (hmean n hn1).2⟩, fun n hn1 hn9 ↦ ?_⟩⟩
  · obtain ⟨-, -, -, -, -, c6, c7, -⟩ := (hs ω hω n hn1 hn10).1 K hK1 hKn
    exact ⟨c6, c7⟩
  · obtain ⟨-, -, -, -, -, c6, -, c8⟩ := (hs ω hω n hn1 hn10).2 K hnK
    refine ⟨fun j hj ↦ c6 j hj.le, c6 n le_rfl, fun s hs ↦ c8 s ⟨?_, hs.2⟩⟩
    rw [scan_calendar]; exact hs.1
  · have h1 := hmean n hn1
    have h2 := hmean (n + 1) (by omega)
    rw [h1.1, h2.1]
    simp only [h1.2, h2.2]
    push_cast; ring

end
end MindFormal.A910SearchReturns

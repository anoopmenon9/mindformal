import MindFormal.Chapters.Ch07.PracticeSequence
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! LI3's full-score persistence and loss tests. Actual clocks and the
endpoint-inclusive count are conclusions of the existing V recursion. -/
namespace MindFormal.NativePractice
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
open PracticeSequence

theorem persistent (G : PhysicalGlobalData N n T Λ) {H : ℝ} (hH : 0 ≤ H)
    (i : Fin N) (hout : G.reads.outputs i=true)
    (qualify : ∀ m : ℕ, (m:ℝ)*G.pause false ≤ H →
      G.reads.actionBar ≤ score G ((m:ℝ)*G.pause false) i)
    (rivals : ∀ m : ℕ, (m:ℝ)*G.pause false ≤ H → ∀ j, j ≠ i →
      G.reads.outputs j=true → score G ((m:ℝ)*G.pause false) j < score G ((m:ℝ)*G.pause false) i) :
    (∀ m : ℕ, m ≤ ⌊H/G.pause false⌋₊ →
      ((G.native H false).search m).event=some ((m:ℝ)*G.pause false,i)) ∧
    (∀ m : ℕ, ⌊H/G.pause false⌋₊ < m → ((G.native H false).search m).event=none) ∧
    ∀ K : ℕ, ⌊H/G.pause false⌋₊ ≤ K →
      ((Finset.range (K+1)).filter fun m ↦ ((G.native H false).search m).event ≠ none).card=
        ⌊H/G.pause false⌋₊+1 := by
  have hs : ∀ m : ℕ, (0:ℝ)+(m:ℝ)*G.pause false ≤ H →
      0 ≤ G.reads.guards false (G.realPath ((m:ℝ)*G.pause false)) i ∧
      ∀ j, j ≠ i → 0 ≤ G.reads.guards false (G.realPath ((m:ℝ)*G.pause false)) j →
      score G ((m:ℝ)*G.pause false) j < score G ((m:ℝ)*G.pause false) i := by
    intro m hm
    simp only [zero_add] at hm
    refine ⟨?_,fun j hj hq ↦ ?_⟩
    · rw [guard_eq,ite_eq_left hout]; linarith [qualify m hm]
    · have ho : G.reads.outputs j=true := by
        by_contra hn
        rw [guard_eq,ite_eq_right hn] at hq
        norm_num at hq
      exact rivals m hm j hj ho
  have hc := native_habit_count (G.native H false) 0 i (G.native H false).initial_release hH
    (by simpa only [zero_add,score] using hs)
  have hz (m : ℕ) : ((G.native H false).search (0+m)).event=((G.native H false).search m).event :=
    congrArg (fun k : ℕ ↦ ((G.native H false).search k).event) (Nat.zero_add m)
  refine ⟨fun m hm ↦ ?_,fun m hm ↦ ?_,fun K hK ↦ ?_⟩
  · simpa only [zero_add,sub_zero] using (hz m).symm.trans (hc.1 m (by simpa using hm))
  · simpa only [sub_zero] using (hz m).symm.trans (hc.2.1 m (by simpa using hm))
  · have he : ((Finset.range (K+1)).filter fun m ↦ ((G.native H false).search m).event ≠ none)=
        ((Finset.range (K+1)).filter fun m ↦ ((G.native H false).search (0+m)).event ≠ none) := by
      ext m
      simp only [Finset.mem_filter,hz m]
    rw [he]
    simpa only [sub_zero] using hc.2.2 K (by simpa using hK)

theorem absent (G : PhysicalGlobalData N n T Λ) (H : ℝ) (i : Fin N)
    (upper : ∀ t ∈ Icc 0 H, score G t i < G.reads.actionBar) :
    ∀ k t, ((G.native H false).search k).event ≠ some (t,i) := by
  intro k t he
  have ha := ((G.native H false).search k).attained t i he
  have hlo := native_event_time_lower (G.native H false) k t i he
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) (G.native H false).positive_pause.le).trans hlo
  have hu := upper t ⟨ht0,ha.2.1⟩
  have hq := ha.2.2
  rw [guard_eq] at hq
  split_ifs at hq <;> linarith

/-- The score deficit contains the complete activity convolution and every
III write. These inequalities are precisely LI3.2's common-release test. -/
theorem devalued (control devalued : PhysicalGlobalData N n T Λ) {H : ℝ} (hH : 0 ≤ H)
    (i : Fin N) (hout : devalued.reads.outputs i=true)
    (bar : control.reads.actionBar=devalued.reads.actionBar)
    (threshold : ∀ m : ℕ, (m:ℝ)*devalued.pause false ≤ H →
      score control ((m:ℝ)*devalued.pause false) i-control.reads.actionBar ≥
      score control ((m:ℝ)*devalued.pause false) i-score devalued ((m:ℝ)*devalued.pause false) i)
    (rivals : ∀ m : ℕ, (m:ℝ)*devalued.pause false ≤ H → ∀ j, j ≠ i →
      devalued.reads.outputs j=true →
      score control ((m:ℝ)*devalued.pause false) i-score control ((m:ℝ)*devalued.pause false) j >
      (score control ((m:ℝ)*devalued.pause false) i-score devalued ((m:ℝ)*devalued.pause false) i)-
      (score control ((m:ℝ)*devalued.pause false) j-score devalued ((m:ℝ)*devalued.pause false) j)) :
    (∀ m : ℕ, m ≤ ⌊H/devalued.pause false⌋₊ →
      ((devalued.native H false).search m).event=some ((m:ℝ)*devalued.pause false,i)) ∧
    (∀ m : ℕ, ⌊H/devalued.pause false⌋₊ < m → ((devalued.native H false).search m).event=none) ∧
    ∀ K : ℕ, ⌊H/devalued.pause false⌋₊ ≤ K →
      ((Finset.range (K+1)).filter fun m ↦ ((devalued.native H false).search m).event ≠ none).card=
        ⌊H/devalued.pause false⌋₊+1 := by
  apply persistent devalued hH i hout
  · intro m hm
    have := threshold m hm
    rw [bar] at this
    linarith
  · intro m hm j hj ho
    linarith [rivals m hm j hj ho]

/-- The general finite recurrence test does not require qualification at
zero or at a pause lattice. Each next release follows the actual last act. -/
theorem sequence (G : PhysicalGlobalData N n T Λ) (H : ℝ) (i : Fin N) {K : ℕ}
    (center radius phase : Fin K → ℝ) (hr : ∀ q, 0 ≤ radius q)
    (hl : ∀ q, 0 ≤ center q-radius q) (hH : ∀ q, center q+radius q ≤ H)
    (hout : G.reads.outputs i=true)
    (before : ∀ q t, phase q ≤ t → t < center q-radius q →
      ∀ j, G.reads.outputs j=true → score G t j<G.reads.actionBar)
    (winner : ∀ q, G.reads.actionBar ≤ score G (center q+radius q) i)
    (rivals : ∀ q, ∀ t ∈ Icc (center q-radius q) (center q+radius q), ∀ j,
      j≠i → G.reads.outputs j=true → G.reads.actionBar ≤ score G t j →
      score G t j ≤ score G t i ∧ (score G t j=score G t i → i ≤ j))
    (initial : ∀ h : 0<K, phase ⟨0,h⟩ ≤ 0)
    (next : ∀ (q : Fin K) (h : q.val+1<K),
      phase ⟨q.val+1,h⟩ ≤ center q-radius q+G.pause false ∧
      center q+radius q+G.pause false ≤ center ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩) :
    ∀ q : Fin K, ∃ t, ((G.native H false).search q.val).event=some (t,i) ∧
      |t-center q| ≤ radius q :=
  PracticeSequence.windows G H (fun _ ↦ i) center radius phase hr hl hH (fun _ ↦ hout)
    before winner rivals initial next

end
end MindFormal.NativePractice

import MindFormal.Chapters.Ch10.A595Paper.NativeBlock
import MindFormal.Chapters.Ch10.L82.PrimitiveFocus
import MindFormal.Run.NativeWindow

set_option linter.style.header false

/-! CR0's attention race on an ordinary block of the continuing run. From the
actual entering envelope and innovation certificate, the foreground
recognition content qualifies for IV throughout the block's second half and
every other content fails its awareness part; IV's own schedule, with its
incoming residual pause and every retained pulse, then focuses that content
there. No focus event or release is supplied. -/
namespace MindFormal.A799PaperRepertoire
noncomputable section
open Set Logic.L82.Paper A595Paper
open scoped NNReal

theorem focus_in_block (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift)
    (hreads : G.reads = (fixedParameters n).mind.reads)
    (hpause : G.pause = (fixedParameters n).mind.pause)
    {a : ℝ} (ha : 0 ≤ a) (entry : Ready n G a) (noise : Quiet n G a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ foreground : Finset (Fin (n + 4)),
      1 ≤ foreground.card ∧ foreground.card ≤ 2 ∧ G.input (a + t) = sensoryCode n foreground)
    (correct : Fin (n + 4))
    (hinput : ∀ t ∈ Ioc (0 : ℝ) 1, G.input (a + t) = sensoryCode n {correct})
    (H : ℝ≥0) (hH : a + 1 ≤ H) :
    ∃ k t, t ∈ Icc (a + 1 / 2) (a + 1) ∧
      ((G.native H true).search k).event = some (t, correct) := by
  have hsize : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := room_bounds hsize
  have hb : 0 ≤ activityNoiseRoom ((n : ℝ) + 4) := by
    unfold activityNoiseRoom
    linarith [hm.1]
  have hν : G.data.activity.ν = 20 := by rw [hdata]; rfl
  have hν' : (20 : ℝ) ≤ G.data.activity.ν := hν.symm.le
  have hc := fixed_joint_clearance_from n G hdata ha hcode entry.lower entry.upper
    entry.traces entry.relations noise.activity noise.relations
  have hχ : (fixedParameters n).χ ≤ 1 / 4096 := by
    change preparedReadScale n ≤ _
    unfold preparedReadScale
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have htarget (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) (s : ℝ) (hs : s ∈ Ioc 0 t) :=
    actual_fixed_targets n G hdata (a + s) {correct} (by simp) (by simp)
      (hinput s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun i ↦ ((hc s ⟨hs.1.le, hs.2.trans ht.2⟩).1 i).2.le)
      (trace_upper_from G ha hsize entry.upper entry.traces noise.activity s
        ⟨hs.1.le, hs.2.trans ht.2⟩)
      (fun i j ↦ ((hc s ⟨hs.1.le, hs.2.trans ht.2⟩).2 i j).le)
  have hfront : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      0 < G.reads.guards true (G.realPath (a + t)) correct := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hx := (activity_window_bracket G ha ht0 correct (lo := 41 / 100) (hi := 1)
      (by norm_num) zero_le_one (by norm_num) hb
      (fun s hs ↦ noise.activity correct s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ ⟨((htarget t ht s hs).2.1 correct (by simp)).le, by
        linarith [(G.target_bounds correct (a + s)).2, G.data.activity.g_pos]⟩)).1
    have he := late_decay_bound hν' ht.1
    have hp := (Real.exp_pos (-G.data.activity.ν * t)).le
    have hx0 := (G.realPath a).property.1 correct
    change 0 ≤ G.x a correct at hx0
    have hl : (39 / 100 : ℝ) < G.x (a + t) correct := by
      dsimp only [activityNoiseRoom] at hx
      nlinarith [mul_nonneg hx0 hp, hm.2]
    have he' := (abs_lt.mp (computational_score_error (fixedParameters n) G
      (a + t) true correct)).1
    rw [hreads]
    change 0 < min (G.x (a + t) correct - 1 / 5)
      ((fixedParameters n).mind.reads.scores true (G.realPath (a + t)) correct - 1 / 4)
    exact lt_min (by linarith) (by linarith)
  have hback : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∀ i, i ≠ correct →
      G.reads.guards true (G.realPath (a + t)) i < 0 := by
    intro t ht i hi
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hx := (activity_window_bracket G ha ht0 i (lo := 0) (hi := 12 / 100)
      le_rfl (by norm_num) (by norm_num) hb
      (fun s hs ↦ noise.activity i s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ ⟨(G.target_bounds i (a + s)).1,
        ((htarget t ht s hs).2.2 i (by simpa using hi)).le⟩)).2
    have he := late_decay_bound hν' ht.1
    have hp := (Real.exp_pos (-G.data.activity.ν * t)).le
    have hxa := entry.upper i
    have hmul := mul_le_mul_of_nonneg_right hxa hp
    have hu : G.x (a + t) i < 1 / 5 := by
      dsimp only [activityNoiseRoom] at hx
      nlinarith [hm.2]
    rw [hreads]
    change min (G.x (a + t) i - 1 / 5)
      ((fixedParameters n).mind.reads.scores true (G.realPath (a + t)) i - 1 / 4) < 0
    exact (min_le_left _ _).trans_lt (by linarith)
  have hp1 : G.pause true = 1 / 10 := by rw [hpause]; rfl
  obtain ⟨k, t, i, ht, he⟩ := native_event_in_window (L := a + 1 / 2) (U := a + 1)
    (G.native H true) (by linarith)
    (by rw [hp1]; linarith) hH correct
    (fun t ht ↦ by
      have hh := hfront (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa only [add_sub_cancel] using hh.le)
  have hq := ((G.native H true).search k).attained t i he
  have hic : i = correct := by
    by_contra hn
    have hb' := hback (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩ i hn
    simp only [add_sub_cancel] at hb'
    exact (not_lt_of_ge hq.2.2) hb'
  exact ⟨k, t, ht, by rw [← hic]; exact he⟩

end
end MindFormal.A799PaperRepertoire

import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.NativeBlock
import MindFormal.Run.NativeWindow

set_option linter.style.header false

namespace MindFormal.A630TM2
noncomputable section
open Set Logic.L82.Paper
open scoped NNReal

theorem half_decay_bound {ν : ℝ} (hν : 10 ≤ ν) : Real.exp (-ν) ≤ 1 / 36 := by
  have he := Real.add_one_le_exp (ν / 2)
  have hp := (Real.exp_pos (ν / 2)).le
  have hm : Real.exp ν = Real.exp (ν / 2) * Real.exp (ν / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hl : (36 : ℝ) ≤ Real.exp ν := by rw [hm]; nlinarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hl

/-- Attention is guaranteed on the original IV schedule, including its
incoming residual pause and all retained pulses. It is never disabled. -/
theorem focus_in_block (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift)
    (hreads : G.reads = (fixedParameters n).mind.reads)
    (hpause : G.pause = (fixedParameters n).mind.pause)
    {a : ℝ} (ha : 0 ≤ a) (entry : Ready n G a) (noise : Quiet n G a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ foreground : Finset (Fin (n + 4)),
      1 ≤ foreground.card ∧ foreground.card ≤ 1 ∧ G.input (a + t) = sensoryCode n foreground)
    (correct : Fin (n + 4))
    (hinput : ∀ t ∈ Ioc (0 : ℝ) 1, G.input (a + t) = sensoryCode n {correct})
    (H : ℝ≥0) (hH : a + 1 ≤ H) :
    (∀ t ∈ Icc (1 / 2 : ℝ) 1,
      (3 / 5 : ℝ) < G.x (a + t) correct ∧
      0 < G.reads.guards true (G.realPath (a + t)) correct) ∧
    ∃ k t i, t ∈ Icc (a + 1 / 2) (a + 1) ∧
      ((G.native H true).search k).event = some (t, i) := by
  have hsize : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := room_bounds hsize
  have hb : 0 ≤ activityNoiseRoom (n + 4) := (activity_noise_room_positive hsize).le
  have hν : G.data.activity.ν = 20 := by rw [hdata]; rfl
  have hc := fixed_joint_clearance_from n G hdata ha hcode entry.lower entry.upper
    entry.traces entry.relations noise.activity noise.relations
  have hχ : (fixedParameters n).χ ≤ 1 / 4096 := by
    have hh := (prepared_read_scale_bounds n).2
    change preparedReadScale n ≤ _
    exact hh.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hfront : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      (3 / 5 : ℝ) < G.x (a + t) correct ∧
      0 < G.reads.guards true (G.realPath (a + t)) correct := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have htarget (s : ℝ) (hs : s ∈ Ioc 0 t) :=
      actual_fixed_targets n G hdata (a + s) {correct} (by simp) (by simp)
        (hinput s ⟨hs.1, hs.2.trans ht.2⟩)
        (fun i ↦ ((hc s ⟨hs.1.le, hs.2.trans ht.2⟩).1 i).2.le)
        (trace_upper_from G ha hsize entry.upper entry.traces noise.activity s
          ⟨hs.1.le, hs.2.trans ht.2⟩)
        (fun i j ↦ ((hc s ⟨hs.1.le, hs.2.trans ht.2⟩).2 i j).le)
    have hx := (activity_window_bracket G ha ht0 correct (lo := 65 / 100) (hi := 1)
      (by norm_num) zero_le_one (by norm_num) hb
      (fun s hs ↦ noise.activity correct s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ ⟨((htarget s hs).2.1 correct (by simp)).le, by
        linarith [(G.target_bounds correct (a + s)).2, G.data.activity.g_pos]⟩)).1
    have he : Real.exp (-G.data.activity.ν * t) ≤ 1 / 36 := by
      rw [hν]
      simpa only [neg_mul] using
        (half_decay_bound (ν := 20 * t) (by linarith [ht.1]))
    have hp := (Real.exp_pos (-G.data.activity.ν * t)).le
    have hx0 := (G.realPath a).property.1 correct
    change 0 ≤ G.x a correct at hx0
    have hl : (3 / 5 : ℝ) < G.x (a + t) correct := by
      dsimp only [activityNoiseRoom] at hx
      nlinarith [mul_nonneg hx0 hp, hm.2]
    have he' := (abs_lt.mp (computational_score_error (fixedParameters n) G
      (a + t) true correct)).1
    refine ⟨hl, ?_⟩
    rw [hreads]
    change 0 < min (G.x (a + t) correct - 1 / 5)
      ((fixedParameters n).mind.reads.scores true (G.realPath (a + t)) correct - 3 / 10)
    exact lt_min (by linarith) (by linarith)
  refine ⟨hfront, ?_⟩
  apply native_event_in_window (G.native H true) (by linarith)
    (by have hp : G.pause true = 1 / 10 := by rw [hpause]; rfl
        change a + 1 / 2 + G.pause true ≤ a + 1
        rw [hp]; linarith) hH correct
  intro t ht
  have hh := (hfront (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  simpa only [add_sub_cancel] using hh.le

end
end MindFormal.A630TM2

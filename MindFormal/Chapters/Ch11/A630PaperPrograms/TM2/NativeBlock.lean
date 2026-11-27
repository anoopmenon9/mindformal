import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Block

set_option linter.style.header false

/-! The continuing ordinary operation contract. Its entry and innovation
conditions concern the actual full run. A foreground is provided by the
literal local view; the V event, score clearance, awareness, and next entry
are conclusions. The residual native release is read from the previous act. -/
namespace MindFormal.A630TM2
noncomputable section
open Set MeasureTheory
open Logic.L82.Paper
open scoped NNReal

theorem foreground_unit_lower {m x0 ν x : ℝ} (hmmax : m ≤ 1 / 128)
    (hx0 : 0 ≤ x0) (hν : 20 ≤ ν)
    (hx : (65 / 100) + (x0 - 65 / 100) * Real.exp (-ν) - m / 16 ≤ x) :
    (643 / 1000 : ℝ) < x := by
  have he := unit_decay_bound hν
  have hp := (Real.exp_pos (-ν)).le
  nlinarith [mul_nonneg hx0 hp]

theorem background_unit_upper {m x0 ν x : ℝ} (hmmax : m ≤ 1 / 128)
    (hx0 : x0 ≤ 11 / 10) (hν : 20 ≤ ν)
    (hx : x ≤ (11 / 100) + (x0 - 11 / 100) * Real.exp (-ν) + m / 16) :
    x < 119 / 1000 := by
  have he := unit_decay_bound hν
  have hp := (Real.exp_pos (-ν)).le
  have hxmul := mul_le_mul_of_nonneg_right hx0 hp
  nlinarith

theorem computational_score_error {N : ℕ} (P : Parameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (t : ℝ) (c : Bool) (i : Fin N) :
    |P.mind.reads.scores c (G.realPath t) i - G.x t i| < 2 * P.χ := by
  have h := PageFamily.score_error P.χ_pos (G.x t i, mindValue (G.state t) i)
  cases c <;> exact h

structure Ready (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit) (a : ℝ) : Prop where
  lower : ∀ i, 3 * activityRoom (n + 4) / 2 ≤ G.x a i
  upper : ∀ i, G.x a i ≤ 11 / 10
  traces : ∀ i, G.r a i () ≤ 2
  relations : ∀ i j, |G.W a i j| ≤ preparedRowRadius n

structure Quiet (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit) (a : ℝ) : Prop where
  activity : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
    |G.driver (a + s).toNNReal (.inr (.inl i)) -
      G.driver a.toNNReal (.inr (.inl i))| ≤ activityNoiseRoom (n + 4)
  relations : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j,
    |G.driver (a + s).toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤
      relationNoiseRoom (n + 4) (preparedRowRadius n)

theorem native_next_command_from {N : ℕ} (P : Parameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hreads : G.reads = P.mind.reads)
    (hpause : G.pause = P.mind.pause) (H : ℝ≥0) {a : ℝ} (hH : a + 1 ≤ H)
    (k : ℕ) (previous correct : Fin N)
    (hevent : ((G.native H false).search k).event = some (a, previous))
    (hfront : (64 / 100 : ℝ) < G.reads.scores false (G.realPath (a + 1)) correct)
    (hback : ∀ i, i ≠ correct → G.reads.scores false (G.realPath (a + 1)) i < 12 / 100) :
    ((G.native H false).search (k + 1)).event = some (a + 1, correct) := by
  have hr := (G.native H false).next_release k a previous hevent
  have hp : G.pause false = 1 := by rw [hpause]; rfl
  simp only [hp] at hr
  have hg : 0 ≤ G.reads.guards false (G.realPath (a + 1)) correct := by
    rw [hreads]
    rw [hreads] at hfront
    change 0 ≤ P.mind.reads.scores false (G.realPath (a + 1)) correct - 2 / 5
    linarith
  apply (native_event_iff ((G.native H false).search (k + 1)) correct).2
  refine ⟨by rw [hr], hH, hg, ?_, ?_, ?_⟩
  · intro s hs hs1 _
    rw [hr] at hs
    exact False.elim (not_lt_of_ge hs hs1)
  · intro i _
    by_cases hi : i = correct
    · subst i; exact le_rfl
    · exact (hback i hi).le.trans (by linarith)
  · intro i _ heq
    by_cases hi : i = correct
    · subst i; exact le_rfl
    · exact False.elim (by linarith [hback i hi])

/-- A singleton local code has the actual score and awareness margins at
the next release. The input at the old endpoint may display another view. -/
theorem fixed_window_scores (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift)
    (hreads : G.reads = (fixedParameters n).mind.reads)
    {a : ℝ} (ha : 0 ≤ a) (entry : Ready n G a) (noise : Quiet n G a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ foreground : Finset (Fin (n + 4)),
      1 ≤ foreground.card ∧ foreground.card ≤ 1 ∧ G.input (a + t) = sensoryCode n foreground)
    (correct : Fin (n + 4))
    (hinput : ∀ t ∈ Ioc (0 : ℝ) 1, G.input (a + t) = sensoryCode n {correct}) :
    (64 / 100 : ℝ) < G.reads.scores false (G.realPath (a + 1)) correct ∧
    (∀ i, i ≠ correct → G.reads.scores false (G.realPath (a + 1)) i < 12 / 100) ∧
    (1 / 5 : ℝ) ≤ G.x (a + 1) correct ∧
    (∀ i, i ≠ correct → ¬ (1 / 5 : ℝ) ≤ G.x (a + 1) i) := by
  have hsize : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := room_bounds hsize
  have hmpos := hm.1
  have hb : 0 ≤ activityNoiseRoom (n + 4) := by unfold activityNoiseRoom; positivity
  have hν : 20 ≤ G.data.activity.ν := by rw [hdata]; exact le_rfl
  have hc := fixed_joint_clearance_from n G hdata ha hcode entry.lower entry.upper
    entry.traces entry.relations noise.activity noise.relations
  have ht (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :=
    actual_fixed_targets n G hdata (a + s) {correct} (by simp) (by simp) (hinput s hs)
      (fun i ↦ ((hc s ⟨hs.1.le, hs.2⟩).1 i).2.le)
      (trace_upper_from G ha hsize entry.upper entry.traces noise.activity s ⟨hs.1.le, hs.2⟩)
      (fun i j ↦ ((hc s ⟨hs.1.le, hs.2⟩).2 i j).le)
  have hx : (643 / 1000 : ℝ) < G.x (a + 1) correct := by
    have hh := (activity_window_bracket G ha zero_le_one correct (lo := 65 / 100) (hi := 1)
      (by norm_num) zero_le_one (by norm_num) hb (noise.activity correct)
      (fun s hs ↦ ⟨((ht s hs).2.1 correct (by simp)).le, by
        linarith [(G.target_bounds correct (a + s)).2, G.data.activity.g_pos]⟩)).1
    apply foreground_unit_lower (x0 := G.x a correct) hm.2
      ((G.realPath a).property.1 correct) hν
    dsimp only [activityNoiseRoom] at hh
    simp only [mul_one] at hh
    convert hh using 1; ring
  have hxback (i : Fin (n + 4)) (hi : i ≠ correct) : G.x (a + 1) i < 119 / 1000 := by
    have hh := (activity_window_bracket G ha zero_le_one i (lo := 0) (hi := 11 / 100)
      le_rfl (by norm_num) (by norm_num) hb (noise.activity i)
      (fun s hs ↦ ⟨(G.target_bounds i (a + s)).1,
        ((ht s hs).2.2 i (by simpa using hi)).le⟩)).2
    apply background_unit_upper hm.2 (entry.upper i) hν
    dsimp only [activityNoiseRoom] at hh
    simp only [mul_one] at hh
    convert hh using 1; ring
  have hχ : (fixedParameters n).χ ≤ 1 / 4096 := by
    have hh := (prepared_read_scale_bounds n).2
    change preparedReadScale n ≤ _
    exact hh.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have he := (abs_lt.mp (computational_score_error (fixedParameters n) G
    (a + 1) false correct)).1
  rw [hreads]
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · intro i hi
    have hv := (abs_lt.mp (computational_score_error (fixedParameters n) G (a + 1) false i)).2
    linarith [hxback i hi]
  · intro i hi
    exact not_le.mpr (by linarith [hxback i hi])

theorem ordinary_operation (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift)
    (hreads : G.reads = (fixedParameters n).mind.reads)
    (hpause : G.pause = (fixedParameters n).mind.pause)
    {a : ℝ} (ha : 0 ≤ a) (entry : Ready n G a) (noise : Quiet n G a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ foreground : Finset (Fin (n + 4)),
      1 ≤ foreground.card ∧ foreground.card ≤ 1 ∧ G.input (a + t) = sensoryCode n foreground)
    (correct : Fin (n + 4))
    (hinput : ∀ t ∈ Ioc (0 : ℝ) 1, G.input (a + t) = sensoryCode n {correct})
    (H : ℝ≥0) (hH : a + 1 ≤ H) (k : ℕ) (previous : Fin (n + 4))
    (hevent : ((G.native H false).search k).event = some (a, previous)) :
    Ready n G (a + 1) ∧
    ((G.native H false).search (k + 1)).event = some (a + 1, correct) ∧
    (1 / 5 : ℝ) ≤ G.x (a + 1) correct ∧
    (∀ i, i ≠ correct → ¬ (1 / 5 : ℝ) ≤ G.x (a + 1) i) := by
  have hr := fixed_block_reentry_from n G hdata ha hcode entry.lower entry.upper
    entry.traces entry.relations noise.activity noise.relations
  have hs := fixed_window_scores n G hdata hreads ha entry noise hcode correct hinput
  exact ⟨⟨fun i ↦ (hr.1 i).1, fun i ↦ (hr.1 i).2, hr.2.1, fun i j ↦ (hr.2.2 i j).le⟩,
    native_next_command_from (fixedParameters n) G hreads hpause H hH k previous correct
      hevent hs.1 hs.2.1, hs.2.2⟩

end
end MindFormal.A630TM2

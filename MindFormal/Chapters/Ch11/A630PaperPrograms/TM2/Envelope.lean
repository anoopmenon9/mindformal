import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Focus

set_option linter.style.header false

namespace MindFormal.A630TM2
noncomputable section
open Set A595Paper Logic.L82.Paper
open scoped NNReal BigOperators

/-- TM2.3--6 on the full continuing path. Neither an enclosure nor a
successful native winner is a field supplied to the construction. -/
structure Envelope (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (a : ℝ) (correct : Fin (n + 4)) (H : ℝ≥0) : Prop where
  fractions : ∀ t ∈ Ioc (0 : ℝ) 1,
    (∀ i, 3 / (23 * (n + 4)) - activityFloor (n + 4) < G.target i (a + t)) ∧
    (16 / 23 - activityFloor (n + 4) < G.target correct (a + t)) ∧
    (∀ i, i ≠ correct → G.target i (a + t) <
      5 / (19 * (n + 4)) - activityFloor (n + 4))
  targets : ∀ t ∈ Ioc (0 : ℝ) 1,
    (∀ i, 2 * activityRoom (n + 4) < G.target i (a + t)) ∧
    (65 / 100 : ℝ) < G.target correct (a + t) ∧
    (∀ i, i ≠ correct → G.target i (a + t) < 11 / 100)
  activity : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
    G.x (a + t) i ∈ Ioo (activityRoom (n + 4)) 2
  reentry : ∀ i, G.x (a + 1) i ∈ Ioo (3 * activityRoom (n + 4) / 2) (11 / 10)
  traces : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, G.r (a + t) i () ≤ 2
  rows : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
    |G.W (a + t) i j| ≤ rowEnvelope (preparedRowRadius n) (rowDecayRoom (n + 4)) t
  rowCeiling : ∀ t ∈ Icc (0 : ℝ) 1,
    rowEnvelope (preparedRowRadius n) (rowDecayRoom (n + 4)) t < 2 * preparedRowRadius n
  rowReentry : rowEnvelope (preparedRowRadius n) (rowDecayRoom (n + 4)) 1 < preparedRowRadius n
  forcingRatio : 6 * (fixedParameters n).c * (n + 4) / rowDecayRoom (n + 4) ≤
    3 * preparedRowRadius n / 128
  coefficients : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
    |rowSource (actualGain G (a + t)) (G.x (a + t) i)
      (G.data.drive (G.input (a + t) i) (G.pulse (a + t) i)
        (mindValue (G.state (a + t)) i)) (fun k ↦ actualPresence G k (a + t)) j| ≤
        6 * (fixedParameters n).c * (n + 4) ∧
    (∑ k, |rowEntry (actualGain G (a + t)) (G.x (a + t) i)
      (fun k ↦ actualPresence G k (a + t)) (G.x (a + t)) j k|) < 3 ∧
    rowDecayRoom (n + 4) < rowEntry (actualGain G (a + t)) (G.x (a + t) i)
      (fun k ↦ actualPresence G k (a + t)) (G.x (a + t)) j j -
      ∑ k ∈ Finset.univ.erase j, |rowEntry (actualGain G (a + t)) (G.x (a + t) i)
        (fun k ↦ actualPresence G k (a + t)) (G.x (a + t)) j k|
  scores : (64 / 100 : ℝ) < G.reads.scores false (G.realPath (a + 1)) correct ∧
    (∀ i, i ≠ correct → G.reads.scores false (G.realPath (a + 1)) i < 12 / 100)
  attention : (∀ t ∈ Icc (1 / 2 : ℝ) 1,
    (3 / 5 : ℝ) < G.x (a + t) correct ∧ 0 < G.reads.guards true (G.realPath (a + t)) correct) ∧
    ∃ k t i, t ∈ Icc (a + 1 / 2) (a + 1) ∧
      ((G.native H true).search k).event = some (t, i)

/-- 25.10.5. P: TM2's fixed member, the actual native entering envelope
and original innovation certificate, at any nonnegative preceding act.
C: every strict target, activity, row and race estimate TM2.3--6, with
the complete normalization pool, prediction loss, binding loss, moving
gain, unbounded vector values, both original races and retained pulses.
The next V winner follows from the actual preceding act and its release;
the IV event is derived on its own schedule. No reset or cap is installed. -/
@[clause "25.10" 5]
theorem result_25_10_5_L635 (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift)
    (hreads : G.reads = (fixedParameters n).mind.reads)
    (hpause : G.pause = (fixedParameters n).mind.pause)
    {a : ℝ} (ha : 0 ≤ a) (entry : Ready n G a) (noise : Quiet n G a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ foreground : Finset (Fin (n + 4)),
      1 ≤ foreground.card ∧ foreground.card ≤ 1 ∧ G.input (a + t) = sensoryCode n foreground)
    (correct : Fin (n + 4))
    (hinput : ∀ t ∈ Ioc (0 : ℝ) 1, G.input (a + t) = sensoryCode n {correct})
    (H : ℝ≥0) (hH : a + 1 ≤ H) :
    Envelope n G a correct H ∧
    ∀ k previous, ((G.native H false).search k).event = some (a, previous) →
      ((G.native H false).search (k + 1)).event = some (a + 1, correct) := by
  have hsize : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc := fixed_joint_clearance_from n G hdata ha hcode entry.lower entry.upper
    entry.traces entry.relations noise.activity noise.relations
  have hru := trace_upper_from G ha hsize entry.upper entry.traces noise.activity
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin (n + 4)) :
      G.input (a + t) i ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨fg, _, _, hf⟩ := hcode t ht
    rw [hf]
    exact ⟨(sensory_code_bounds n fg i).1.le, (sensory_code_bounds n fg i).2⟩
  have htarg (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :=
    actual_fixed_targets n G hdata (a + t) {correct} (by simp) (by simp) (hinput t ht)
      (fun i ↦ ((hc t ⟨ht.1.le, ht.2⟩).1 i).2.le) (hru t ⟨ht.1.le, ht.2⟩)
      (fun i j ↦ ((hc t ⟨ht.1.le, ht.2⟩).2 i j).le)
  have hs := fixed_window_scores n G hdata hreads ha entry noise hcode correct hinput
  refine ⟨?_, fun k previous he ↦ native_next_command_from (fixedParameters n) G hreads
    hpause H hH k previous correct he hs.1 hs.2.1⟩
  constructor
  · intro t ht
    have hf := actual_fixed_fractions n G hdata (a + t) {correct} (by simp) (by simp)
      (hinput t ht) (fun i ↦ ((hc t ⟨ht.1.le, ht.2⟩).1 i).2.le)
      (hru t ⟨ht.1.le, ht.2⟩) (fun i j ↦ ((hc t ⟨ht.1.le, ht.2⟩).2 i j).le)
    exact ⟨hf.1, hf.2.1 correct (by simp), fun i hi ↦ hf.2.2 i (by simpa using hi)⟩
  · intro t ht
    exact ⟨(htarg t ht).1, (htarg t ht).2.1 correct (by simp),
      fun i hi ↦ (htarg t ht).2.2 i (by simpa using hi)⟩
  · intro t ht i
    exact (hc t ht).1 i
  · intro i
    apply activity_reentry_strict_from G ha hsize (by rw [hdata]; exact le_rfl)
      i (entry.lower i) (entry.upper i) (noise.activity i)
    intro t ht
    exact ((htarg t ht).1 i).le
  · exact hru
  · exact fixed_row_envelope_from n G hdata ha zero_le_one hu
      (fun t ht i ↦ ⟨((hc t ht).1 i).1.le, ((hc t ht).1 i).2.le⟩)
      entry.relations noise.relations
  · exact (constructed_row_envelope hsize (prepared_radius_positive n)).1
  · exact (constructed_row_envelope hsize (prepared_radius_positive n)).2
  · exact presence_forcing_room hsize (prepared_presence_bounds n).2.2
  · intro t ht i j
    have hχ : (fixedParameters n).χ ≤ 1 / (1024 * (↑(n + 4) : ℝ)) := by
      simpa only [fixedParameters, Nat.cast_add, Nat.cast_ofNat] using
        (prepared_read_scale_bounds n).2
    have hp : (fixedParameters n).c ≤ activityRoom ↑(n + 4) / (16 * ↑(n + 4)) := by
      simpa only [fixedParameters, Nat.cast_add, Nat.cast_ofNat] using
        (prepared_presence_bounds n).2.1
    simpa only [Nat.cast_add, Nat.cast_ofNat] using actual_row_coefficients (fixedParameters n)
      G hdata hχ hp (a + t) (hu t ht)
      (fun i ↦ by simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (show G.x (a + t) i ∈ Icc (activityRoom (n + 4)) 2 from
          ⟨((hc t ht).1 i).1.le, ((hc t ht).1 i).2.le⟩)) i j
  · exact ⟨hs.1, hs.2.1⟩
  · exact focus_in_block n G hdata hreads hpause ha entry noise hcode correct hinput H hH

end
end MindFormal.A630TM2

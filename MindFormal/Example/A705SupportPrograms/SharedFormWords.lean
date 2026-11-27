import MindFormal.Example.A705SupportPrograms.SharedFormQueryLoads

set_option linter.style.header false
set_option linter.style.longLine false

/-! The fixed word interface after `T₀`: during letter `j`'s aperture only that letter's content
receives `.5`; between apertures nothing is received; every aperture lies in `[T₀, 14018.3]`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal
open A617PaperConsumers.Formation (Word ready horizon wordInput readTime aperture letter presented
  presented_at_aperture preparation)
attribute [local instance] Classical.decEq Classical.propDecidable

theorem aperture_range (w : Word) (j : Fin w.1.val) :
    14010 ≤ aperture j.val ∧ aperture j.val + 3 / 10 ≤ 140183 / 10 := by
  have hj : j.val ≤ 2 := by have := w.1.isLt; omega
  have hjR : (j.val : ℝ) ≤ 2 := by exact_mod_cast hj
  have h0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  unfold aperture ready
  constructor <;> linarith

theorem read_last (w : Word) (hk : w.1.val ≠ 0) :
    readTime w = aperture (w.1.val - 1) + 3 / 10 := by
  unfold readTime; rw [ite_eq_right hk]

theorem read_empty (w : Word) (hk : w.1.val = 0) : readTime w = 14010 := by
  unfold readTime; rw [ite_eq_left hk]; rfl

theorem letter_inj {c d : Fin 2} : letter c = letter d ↔ c = d := by
  constructor
  · intro h; exact Fin.ext (congrArg (fun k : Fin 6 ↦ k.val) h)
  · intro h; rw [h]

/-- During letter `j`'s aperture. -/
theorem word_cue (w : Word) (j : Fin w.1.val) {t : ℝ} (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10))
    (c : Fin 2) : wordInput w t (letter c) = if c = w.2 j then 1 / 2 else 0 := by
  unfold wordInput
  have h := presented_at_aperture w j t ht (letter c)
  by_cases hc : c = w.2 j
  · rw [ite_eq_left (h.mpr (by rw [hc])), ite_eq_left hc]
  · rw [ite_eq_right (fun hp ↦ hc (letter_inj.mp (h.mp hp))), ite_eq_right hc]

/-- Between the last two apertures. -/
theorem word_gap (w : Word) (hk : 2 ≤ w.1.val) {t : ℝ}
    (ht : t ∈ Ioo (aperture (w.1.val - 2) + 3 / 10) (aperture (w.1.val - 1))) (i : Fin 6) :
    wordInput w t i = 0 := by
  unfold wordInput
  rw [ite_eq_right]
  rintro ⟨j, -, hj1, hj2⟩
  unfold aperture at ht hj1 hj2
  have hjk : j.val < w.1.val := j.isLt
  rcases (show j.val = w.1.val - 1 ∨ j.val ≤ w.1.val - 2 by omega) with h | h
  · have : (j.val : ℝ) = (w.1.val - 1 : ℕ) := by exact_mod_cast h
    rw [this] at hj2
    linarith [ht.2]
  · have : (j.val : ℝ) ≤ (w.1.val - 2 : ℕ) := by exact_mod_cast h
    linarith [ht.1]

theorem gap_aperture (w : Word) (hk : 2 ≤ w.1.val) :
    aperture (w.1.val - 2) + 3 / 10 = aperture (w.1.val - 1) - 37 / 10 := by
  unfold aperture
  have h : ((w.1.val - 1 : ℕ) : ℝ) = ((w.1.val - 2 : ℕ) : ℝ) + 1 := by
    have : w.1.val - 1 = (w.1.val - 2) + 1 := by omega
    rw [this]; push_cast; ring
  rw [h]; ring

theorem FormRun.query_input {G : PhysicalGlobalData 6 2 Unit Unit} {stage : Fin 3} {w : Word}
    (F : FormRun G stage w) {t : ℝ} (ht : t ∈ Icc (14010 : ℝ) (140183 / 10)) (i : Fin 6) :
    G.input t i = wordInput w t i := by
  rw [F.input t ⟨by linarith [ht.1], ht.2⟩ i, ite_eq_right (by rw [ready_eq]; linarith [ht.1])]

theorem word_input_values (w : Word) (t : ℝ) (i : Fin 6) : wordInput w t i = 0 ∨ wordInput w t i = 1 / 2 := by
  unfold wordInput; split_ifs <;> simp

theorem FormRun.zero_before {G : PhysicalGlobalData 6 2 Unit Unit} {stage : Fin 3} {w : Word}
    (F : FormRun G stage w) (h0 : stage = 0) : ∀ s ∈ Ico (0 : ℝ) 14010, ∀ i : Fin 6, G.input s i = 0 := by
  intro s hs i
  rw [F.input s ⟨hs.1, by linarith [hs.2]⟩ i, ite_eq_left (by rw [ready_eq]; exact hs.2)]
  unfold preparation
  subst h0
  simp

theorem FormRun.retained_quiet {G : PhysicalGlobalData 6 2 Unit Unit} {w : Word}
    (F : FormRun G 1 w) : ∀ s ∈ Ioo 4000 14010, G.input s 0 = 0 ∧ G.input s 1 = 0 := by
  intro s hs
  have hH : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hr : s < ready := by rw [ready_eq]; exact hs.2
  rw [F.input s hH 0, F.input s hH 1, ite_eq_left hr, ite_eq_left hr]
  unfold preparation
  have h1 : ¬ s ≤ 4000 := by linarith [hs.1]
  simp [h1]

theorem FormRun.final_quiet {G : PhysicalGlobalData 6 2 Unit Unit} {w : Word}
    (F : FormRun G 2 w) : ∀ s ∈ Ioo 14000 14010, G.input s 0 = 0 ∧ G.input s 1 = 0 := by
  intro s hs
  have hH : s ∈ Icc (0 : ℝ) (140183 / 10) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hr : s < ready := by rw [ready_eq]; exact hs.2
  rw [F.input s hH 0, F.input s hH 1, ite_eq_left hr, ite_eq_left hr]
  unfold preparation
  have h1 : ¬ s ≤ 4000 := by linarith [hs.1]
  have h2 : ¬ s ≤ 14000 := by linarith [hs.1]
  simp [h1, h2]

end
end MindFormal.A705SupportPrograms.Shared

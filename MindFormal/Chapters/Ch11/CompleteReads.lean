import MindFormal.Chapters.Ch11.CompleteState
import MindFormal.Run.NativeWindow
set_option linter.style.header false

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A complete-state bound transfers both strict sides of every Lipschitz
read. This is the pathwise implication used on the constructed common event. -/
theorem complete_terminal_read (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (R : LearningReference E.mind.drift H) (ω : Ω)
    (B : Set (MindState (Fin N) n T Λ)) (e : ℝ)
    (hpath : ∀ t ∈ Icc (0 : ℝ) H,
      ‖(E.supportHistory ω).state t - R.path.IccExtend H.coe_nonneg t‖ ≤ e ∧
        (E.supportHistory ω).state t ∈ B)
    (href : ∀ t, R.path t ∈ B)
    (f : PhysicalState N n T Λ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ s : PhysicalState N n T Λ, s.val ∈ B →
      ∀ s' : PhysicalState N n T Λ, s'.val ∈ B → |f s - f s'| ≤ L * ‖s.val-s'.val‖)
    (t a : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    (a + L*e < f (R.realPath t) → a < f ((E.supportHistory ω).realPath t)) ∧
    (f (R.realPath t) < a - L*e → f ((E.supportHistory ω).realPath t) < a) := by
  have hr : (R.realPath t).val ∈ B := href _
  have hd := (hf ((E.supportHistory ω).realPath t) (hpath t ht).2
    (R.realPath t) hr).trans (mul_le_mul_of_nonneg_left (hpath t ht).1 hL)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  constructor <;> intro hm <;> linarith

/-- The first original native action has the protected label by the ready
time. Every wrong eligible score is excluded throughout the deadline, and
the native initial release is proved to be zero. Earlier emission is allowed
and must have the same correct label. -/
theorem complete_first_action (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (R : LearningReference E.mind.drift H) (ω : Ω)
    (B : Set (MindState (Fin N) n T Λ)) (e : ℝ)
    (hpath : ∀ t ∈ Icc (0 : ℝ) H,
      ‖(E.supportHistory ω).state t - R.path.IccExtend H.coe_nonneg t‖ ≤ e ∧
        (E.supportHistory ω).state t ∈ B)
    (href : ∀ t, R.path t ∈ B)
    (L : ℝ) (hL : 0 ≤ L)
    (hscore : ∀ i, E.mind.reads.outputs i = true →
      ∀ s : PhysicalState N n T Λ, s.val ∈ B →
      ∀ s' : PhysicalState N n T Λ, s'.val ∈ B →
        |E.mind.reads.scores false s i - E.mind.reads.scores false s' i| ≤ L * ‖s.val-s'.val‖)
    (w : Fin N) (hw : E.mind.reads.outputs w = true)
    (ready : ℝ) (hready : ready ∈ Icc (0 : ℝ) H)
    (hwrong : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, E.mind.reads.outputs i = true → i ≠ w →
      E.mind.reads.scores false (R.realPath t) i < E.mind.reads.actionBar - L*e)
    (hcorrect : E.mind.reads.actionBar + L*e <
      E.mind.reads.scores false (R.realPath ready) w) :
    ∃ t ∈ Icc 0 ready, (((E.supportHistory ω).native H false).search 0).event = some (t,w) := by
  let G := E.supportHistory ω
  let S := G.native H false
  have hc := (complete_terminal_read E H R ω B e hpath href
    (fun s ↦ E.mind.reads.scores false s w) L hL (hscore w hw)
    ready E.mind.reads.actionBar hready).1 hcorrect
  have hqual : 0 ≤ G.reads.guards false (G.realPath ready) w := by
    change 0 ≤ if E.mind.reads.outputs w then
      E.mind.reads.output (physicalReadState w (G.realPath ready)) - E.mind.reads.actionBar else -1
    rw [hw]
    change 0 ≤ E.mind.reads.scores false (G.realPath ready) w - E.mind.reads.actionBar
    linarith
  obtain ⟨t, i, he, ht⟩ := native_qualified_by (S.search 0)
    ⟨by rw [S.initial_release]; exact hready.1, hready.2⟩ w hqual
  have ha := (S.search 0).attained t i he
  have ht0 : 0 ≤ t := by simpa only [S.initial_release] using ha.1
  have hi : E.mind.reads.outputs i = true := by
    by_contra hn
    have hf : E.mind.reads.outputs i = false := Bool.eq_false_iff.mpr hn
    have hg := ha.2.2
    change 0 ≤ if E.mind.reads.outputs i then
      E.mind.reads.output (physicalReadState i (G.realPath t)) -
        E.mind.reads.actionBar else -1 at hg
    rw [hf] at hg
    norm_num at hg
  have hiw : i = w := by
    by_contra hn
    have hb := (complete_terminal_read E H R ω B e hpath href
      (fun s ↦ E.mind.reads.scores false s i) L hL (hscore i hi)
      t E.mind.reads.actionBar ⟨ht0, ha.2.1⟩).2 (hwrong t ⟨ht0, ha.2.1⟩ i hi hn)
    have hg := ha.2.2
    change 0 ≤ if E.mind.reads.outputs i then
      E.mind.reads.output (physicalReadState i (G.realPath t)) -
        E.mind.reads.actionBar else -1 at hg
    rw [hi] at hg
    change 0 ≤ E.mind.reads.scores false (G.realPath t) i - E.mind.reads.actionBar at hg
    linarith
  exact ⟨t, ⟨ht0, ht⟩, hiw ▸ he⟩

/-- PG1.20's inverted positive-noise margin. Its positivity is checked by
the caller together with `b > 0`; the error constant is exactly the entry's. -/
theorem complete_error_le_half {H L δ b A m : ℝ}
    (hb : b ≤ (m / 4) * Real.exp (-(2 * L * H)) - δ - A) :
    completeError H L δ b A ≤ m / 2 := by
  have hh := mul_le_mul_of_nonneg_right hb (Real.exp_pos (2 * L * H)).le
  have he : Real.exp (-(2 * L * H)) * Real.exp (2 * L * H) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold completeError
  nlinarith [congrArg (fun x : ℝ ↦ m * x) he]

end
end MindFormal.Page

import MindFormal.Example.PageBankProbability
set_option linter.style.header false

/-! Mark readouts and the finite resource and accuracy bills of PG1.14e. -/
namespace MindFormal.PageBank
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem inputScale_strictMono : StrictMono inputScale := by
  intro j k hjk
  have hh : (103 / 100 : ℝ) ^ j < (103 / 100) ^ k :=
    (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 103 / 100) hjk)
  dsimp [inputScale, relationScale]
  linarith

/-- The sensory scale, as distinguished from the tenfold high operand,
has the entry's maximum for every gate of every nonempty finite program. -/
theorem sensory_scale_bound {n : ℕ} (j : Fin n) :
    inputScale j ≤ 100 * (1 + 5 * (103 / 100 : ℝ) ^ (n - 1)) :=
  inputScale_strictMono.monotone (show j.val ≤ n - 1 by omega)

/-- Every possible menu read is bounded, including incorrect or excess
action histories. The bound on a high operand is ten times the sensory scale. -/
theorem menu_bound {n : ℕ} (m : Mode n) :
    ‖menu m‖ ≤ 10 * (100 * (1 + 5 * (103 / 100 : ℝ) ^ (n - 1))) := by
  have hb := inputScale_ge (n - 1)
  rw [pi_norm_le_iff_of_nonneg (by dsimp [inputScale, relationScale] at hb; linarith)]
  intro i
  have hm : 0 ≤ menu m i := menu_nonnegative m i
  rw [Real.norm_eq_abs, abs_of_nonneg hm]
  rcases m with _ | (_ | ⟨j, b₁, b₂⟩)
  · fin_cases i <;> norm_num [menu, PageDelivery.header] <;>
      dsimp [inputScale, relationScale] at hb <;> linarith
  · change 0 ≤ _
    dsimp [inputScale, relationScale] at hb
    linarith
  · have hj := sensory_scale_bound j
    have hpos := inputScale_ge j
    cases b₁ <;> cases b₂ <;> fin_cases i <;>
      norm_num [menu, PageDelivery.gateInput] <;> linarith

/-- Successive gate offers differ even when their operand bits coincide:
the C coordinate has a strictly increasing scale. -/
theorem gate_input_changes {j k : ℕ} (hjk : j < k) (a b c d : Bool) :
    PageDelivery.gateInput (inputScale j) a b ≠
      PageDelivery.gateInput (inputScale k) c d := by
  intro he
  have hh := congrFun he 2
  have hs := inputScale_strictMono hjk
  simpa only [PageDelivery.gateInput, Matrix.cons_val_two, Matrix.cons_val_one,
    Matrix.cons_val_zero] using ne_of_lt hs hh

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0) (ω : Ω) (B : ℝ≥0)

local notation "run" => StateExperiment.supportHistory (experiment P s hs G hG H) ω

/-- The marks copied from the original native record equal the ideal marks
at every prefix, hence at every machine-step boundary. -/
theorem marks_correct (hc : programCorrect P s hs G hG H ω B)
    {k : ℕ} (hk : k ≤ n) :
    copiedMarks P (fun j ↦ ((((run).native B false).search (j.val + 1)).event).elim
      0 Prod.snd) k = idealMarks P k := by
  apply copiedMarks_eq_of_bits P _ hk
  intro j _
  obtain ⟨i, hi, hb⟩ := (hc j).1
  simpa only [hi, Option.elim] using hb

/-- Any grouping of the finite gate list into L gates per step inherits
the same simultaneous certificate, without an additional probability bill. -/
theorem step_marks_correct (hc : programCorrect P s hs G hG H ω B)
    {L N : ℕ} (hsize : n = L * N) (j : ℕ) (hj : j ≤ N) :
    copiedMarks P (fun k ↦ ((((run).native B false).search (k.val + 1)).event).elim
      0 Prod.snd) (L * j) = idealMarks P (L * j) := by
  apply marks_correct P s hs G hG H ω B hc
  rw [hsize]
  exact Nat.mul_le_mul_left L hj

/-- On the certificate every gate returns by the stated finite runtime. -/
theorem runtime_bound (hc : programCorrect P s hs G hG H ω B) (j : Fin n) :
    ∃ t i, (((run).native B false).search (j.val + 1)).event = some (t, i) ∧
      t ≤ 1 / 100 + n * (1 / 5) := by
  obtain ⟨i, hi, _⟩ := (hc j).1
  refine ⟨_, i, hi, ?_⟩
  have hh : (blockClock P s hs G hG H (j.val + 1) ω : ℝ) ≤
      (1 / 100 : ℝ) + ((j.val + 1 : ℕ) : ℝ) * (1 / 5) := by
    exact_mod_cast blockClock_bound P s hs G hG H (j.val + 1) ω
  have hn : ((j.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast j.isLt
  linarith

/-- Arbitrarily small finite-program error with strictly positive noise:
the same event carries every bit, focus, saved prefix and step boundary. -/
theorem accuracy {p ε : ℝ} (hp : 0 < p) (hp1 : p < 1) (hε : 0 < ε)
    (hsmall : p ≤ ε / (2 * (n + 1)))
    (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) :
    ∃ good : Set Ω, MeasurableSet good ∧ G.μ.real goodᶜ < ε ∧
      ∀ ω ∈ good, programCorrect P (noiseScale p) (noiseScale_pos hp hp1) G hG H ω H := by
  obtain ⟨_, good, hm, _, _, hb, hc⟩ := bank_guarantee P G hG H hp hp1 hH
  exact ⟨good, hm, hb.trans_lt (product_error_lt hp hp1 hε n hsmall), hc⟩

end
end MindFormal.PageBank

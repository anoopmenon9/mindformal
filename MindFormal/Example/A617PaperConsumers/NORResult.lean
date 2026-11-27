import MindFormal.Example.A617PaperConsumers.NORProbability

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem inputScale_strictMono {N : ℕ} (hN : 5 ≤ N) : StrictMono (inputScale N) := by
  intro j k hjk
  have hh := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 103 / 100) hjk
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  dsimp [inputScale, relationScale]
  nlinarith [mul_pos (sq_pos_of_pos hn) (sub_pos.mpr hh)]

theorem sensory_scale_bound {N n : ℕ} (hN : 5 ≤ N) (j : Fin n) :
    inputScale N j ≤ 100 * N ^ 2 * (1 + 5 * (103 / 100 : ℝ) ^ n) :=
  (inputScale_strictMono hN).monotone j.isLt.le

/-- This includes all menus, including incorrect and excess histories. -/
theorem menu_bound {N n : ℕ} (hN : 5 ≤ N) (m : ReceivedMode n) :
    ‖menu hN m‖ ≤ 1000 * N ^ 2 * (1 + 5 * (103 / 100 : ℝ) ^ n) := by
  let U := inputScale N n
  have hU : 600 * N ^ 2 ≤ U := by
    have hr := relationScale_ge n
    have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ 100 * (N : ℝ) ^ 2 by positivity)
    dsimp [U, inputScale]; nlinarith
  have hUp : 0 ≤ U := (inputScale_pos N n hN).le
  have heq : 1000 * N ^ 2 * (1 + 5 * (103 / 100 : ℝ) ^ n) = 10 * U := by
    dsimp [U, inputScale, relationScale]; ring
  rw [heq]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (menu_nonnegative hN m i)]
  have hm := primaryLevel_bounds m
  have hp : (1 : ℝ) ≤ 10 * U := by
    have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  by_cases hi0 : i = port hN 0
  · subst i
    have he (U : ℝ) (a b : Bool) := display_at_port hN U a b 0
    have hn : port hN 0 ≠ port hN 1 := by
      intro h
      have := congrArg Fin.val h
      norm_num [port] at this
    rcases m with ⟨_ | (_ | ⟨j, a, b⟩), v, c⟩ <;>
      simp only [menu, he, readback_at_port,
        ite_true, ite_eq_right hn, add_zero, zero_add] <;>
      linarith
  · by_cases hi1 : i = port hN 1
    · subst i
      have he (U : ℝ) (a b : Bool) := display_at_port hN U a b 1
      rcases m with ⟨_ | (_ | ⟨j, a, b⟩), v, c⟩ <;>
        simp only [menu, he, readback_at_port,
          ite_eq_right hi0, ite_true, zero_add] <;>
        linarith
    · rcases m with ⟨_ | (_ | ⟨j, a, b⟩), v, c⟩
      · simp only [menu, ite_eq_right hi0, ite_eq_right hi1, add_zero]
        exact (display_le hN (by positivity) false false i).trans (by nlinarith)
      · simp only [menu, ite_eq_right hi0, ite_eq_right hi1, add_zero]
        exact (readback_le hN hUp v i).trans (by linarith)
      · simp only [menu, ite_eq_right hi0, ite_eq_right hi1, add_zero]
        exact (display_le hN (inputScale_pos N j hN).le a b i).trans
          (mul_le_mul_of_nonneg_left ((inputScale_strictMono hN).monotone j.isLt.le)
            (by norm_num))

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
  (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s) (P : PageBank.Program M n)
  (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (H : ℝ≥0)
  (ω : Ω) (D : ℝ≥0)

local notation "run" => StateExperiment.supportHistory (experiment hN s hs P G hG H) ω

theorem marks_correct (hc : programCorrect hN s hs P G hG H ω D)
    {k : ℕ} (hk : k ≤ n) :
    PageBank.copiedMarks P (fun j ↦ toGate
      (((((run).native D false).search (j.val + 1)).event).elim (label hN 0) Prod.snd)) k =
        PageBank.idealMarks P k := by
  apply PageBank.copiedMarks_eq_of_bits P _ hk
  intro j _
  obtain ⟨i, hi, hb⟩ := (hc j).1
  have hlabel : (toGate i == 2) = (i == label hN 2) := by
    have hd := (hc j).1
    have hbits := hb
    have hp : i = label hN 0 ∨ i = label hN 1 ∨ i = label hN 2 := by
      have ha := (((run).native D false).search (j.val + 1)).attained _ i hi
      have hg := ha.2.2
      rw [action_guard hN s (run) rfl] at hg
      have hi3 : i.val < 3 := by
        by_contra hn
        rw [ite_eq_right hn] at hg
        norm_num at hg
      have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hv with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hp with rfl | rfl | rfl <;> rw [toGate_label] <;> rfl
  simpa only [hi, Option.elim, hlabel] using hb

theorem runtime_bound (hc : programCorrect hN s hs P G hG H ω D) (j : Fin n) :
    ∃ t i, (((run).native D false).search (j.val + 1)).event = some (t, i) ∧
      t ≤ 1 / 100 + n * (1 / 5) := by
  obtain ⟨i, hi, _⟩ := (hc j).1
  refine ⟨_, i, hi, ?_⟩
  have hh : (blockClock hN s hs P G hG H (j.val + 1) ω : ℝ) ≤
      (1 / 100 : ℝ) + ((j.val + 1 : ℕ) : ℝ) * (1 / 5) := by
    exact_mod_cast blockClock_bound hN s hs P G hG H (j.val + 1) ω
  have hn : ((j.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast j.isLt
  linarith

theorem accuracy {p ε : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hsmall : p ≤ ε / (2 * (n + 1))) (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) :
    ∃ good : Set Ω, MeasurableSet good ∧ G.μ.real goodᶜ < ε ∧
      ∀ ω ∈ good, programCorrect hN (noiseScale N p) (noiseScale_pos hN hp hp1)
        P G hG H ω H := by
  obtain ⟨_, good, hm, _, _, hb, hc⟩ := program_guarantee hN P G hG H hp hp1 hH
  exact ⟨good, hm, hb.trans_lt (product_error_lt hN hp hp1 n hsmall), hc⟩

end
end MindFormal.A617PaperConsumers.Moving.NOR

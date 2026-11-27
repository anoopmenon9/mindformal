/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A1029AttentionTiming.ScheduleCorridor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, §7: on the corridor event IV selects the prescribed winner at
every release `mρ`, `m ≤ ms`, with winner gaps above `1/2` and threshold margins above `7/4`, every
content aware throughout `[0, H]`. These are native selections on the actual run. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The exponential average of a nonnegative target is at least the decayed start. -/
theorem targetAvg_ge {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-G.data.activity.ν * r) * mindActivity (G.state a) i ≤ targetAvg G i a r := by
  unfold targetAvg
  rw [expConv_eq]
  have h : 0 ≤ ∫ w in (0 : ℝ)..r, Real.exp (-G.data.activity.ν * (r - w)) * G.target i (a + w) :=
    intervalIntegral.integral_nonneg hr fun w _ ↦
      mul_nonneg (Real.exp_pos _).le (G.target_bounds i _).1
  have := G.data.activity.ν_pos
  nlinarith

namespace Schedule

variable (S : Schedule) {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω (PageReductions.NativeBit.Coord (S.k + 2)))
  (hG : CompletedEquationGround G)

/-- The corridor event: activity innovations within `1/4`, value innovations within `h_v`. -/
def Corridor (ω : Ω) : Prop :=
  (∀ i, ∀ r ∈ Icc 0 S.horizon, |innov (S.run G hG ω) i 0 r| ≤ 1 / 4) ∧
    ∀ i d, ∀ r ∈ Icc 0 S.horizon, |S.vξ G hG ω i d r| ≤ S.hv

/-- (5) on the construction: every content stays above `α + 1/2` through `H`. -/
theorem aware {ω : Ω} (hc : S.Corridor G hG ω) (i : Fin (S.k + 2)) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) : S.α + 1 / 2 ≤ mindActivity ((S.run G hG ω).state t) i := by
  have henv := (window_envelope (S.run G hG ω) i (a := 0) (h := 1 / 4) le_rfl ht.1
    fun u hu ↦ hc.1 i u ⟨hu.1, hu.2.trans ht.2⟩).1
  have hlow := targetAvg_ge (S.run G hG ω) i (a := 0) ht.1
  have h0 : mindActivity ((S.run G hG ω).state 0) i = (S.α + 1) * Real.exp S.horizon := by
    rw [run_start]; rfl
  have hν : (S.run G hG ω).data.activity.ν = 1 := rfl
  rw [h0, hν] at hlow
  rw [zero_add] at henv
  have he : Real.exp (-1 * t) * Real.exp S.horizon ≥ 1 := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [ht.2])
  have hα := S.α_nonneg
  have h1 : S.α + 1 ≤ Real.exp (-1 * t) * ((S.α + 1) * Real.exp S.horizon) := by nlinarith
  have := le_max_left (targetAvg (S.run G hG ω) i 0 t - 2 * (1 / 4)) 0
  linarith

/-- The run's attention score of content `i` at time `t`. -/
def runScore (ω : Ω) (i : Fin (S.k + 2)) (t : ℝ) : ℝ :=
  (S.run G hG ω).reads.attention (physicalReadState i ((S.run G hG ω).realPath t))

theorem runScore_eq (ω : Ω) (i : Fin (S.k + 2)) (t : ℝ) :
    S.runScore G hG ω i t = readValue S.point S.score (fun d ↦ S.vv G hG ω i d t) := rfl

/-- Each score is within `8 L_Y h_v = 1/8` of its datum at every release. -/
theorem score_near {ω : Ω} (hc : S.Corridor G hG ω) (i : Fin (S.k + 2)) (m : Fin (S.ms + 1)) :
    |S.runScore G hG ω i (m * S.ρ) - S.score (i, m)| ≤ 1 / 8 := by
  have ht : (m : ℝ) * S.ρ ∈ Icc 0 S.horizon :=
    ⟨mul_nonneg (Nat.cast_nonneg _) S.ρ_pos.le, S.release_le⟩
  have herr : ∑ d, |S.vv G hG ω i d (m * S.ρ) - S.point (i, m) d| ≤ 8 * S.hv := by
    rw [Fin.sum_univ_two]
    have h0 := S.err_bound G hG ω hc.2 i 0 ht
    have h1 := S.err_bound G hG ω hc.2 i 1 ht
    unfold err at h0 h1
    change |S.vv G hG ω i 0 (m * S.ρ) - S.refValue i (m * S.ρ) 0| +
      |S.vv G hG ω i 1 (m * S.ρ) - S.refValue i (m * S.ρ) 1| ≤ _
    linarith
  have hL := readConst_pos S.point S.score
  have hlow := readValue_lower S.point S.score S.point_deficit (i, m)
    (fun d ↦ S.vv G hG ω i d (m * S.ρ))
  have hup := readValue_upper S.point S.score (i, m) (fun d ↦ S.vv G hG ω i d (m * S.ρ))
  have hprod : readConst S.point S.score * ∑ d, |S.vv G hG ω i d (m * S.ρ) - S.point (i, m) d|
      ≤ 1 / 8 := by
    calc readConst S.point S.score * ∑ d, |S.vv G hG ω i d (m * S.ρ) - S.point (i, m) d|
        ≤ readConst S.point S.score * (8 * S.hv) := mul_le_mul_of_nonneg_left herr hL.le
      _ = 1 / 8 := by unfold hv lip; field_simp; ring
  rw [runScore_eq, abs_le]
  constructor <;> linarith

/-- **The native winner at release `m`**, with gap above `1/2` over every rival and margin above
`7/4` over the threshold. -/
theorem winner {ω : Ω} (hc : S.Corridor G hG ω) (m : Fin (S.ms + 1)) :
    NativeWinner (focusGuard (S.run G hG ω) (m * S.ρ)) (focusScore (S.run G hG ω) (m * S.ρ))
      (S.word m) ∧
    (∀ j, j ≠ S.word m → S.runScore G hG ω j (m * S.ρ) + 1 / 2 <
      S.runScore G hG ω (S.word m) (m * S.ρ)) ∧
    S.bar + 7 / 4 < S.runScore G hG ω (S.word m) (m * S.ρ) := by
  have ht : (m : ℝ) * S.ρ ∈ Icc 0 S.horizon :=
    ⟨mul_nonneg (Nat.cast_nonneg _) S.ρ_pos.le, S.release_le⟩
  have hw := abs_le.mp (S.score_near G hG hc (S.word m) m)
  have hsw : S.score (S.word m, m) = -3 * (m : ℝ) + 1 := by simp [score]
  have hrival (j : Fin (S.k + 2)) (hj : j ≠ S.word m) :
      S.runScore G hG ω j (m * S.ρ) + 1 / 2 < S.runScore G hG ω (S.word m) (m * S.ρ) := by
    have h := abs_le.mp (S.score_near G hG hc j m)
    have hs : S.score (j, m) = -3 * (m : ℝ) := by simp [score, hj]
    linarith [h.2, hw.1]
  have hmle : (m : ℝ) ≤ S.ms := by exact_mod_cast Nat.lt_succ_iff.mp m.2
  have hbar : S.bar + 7 / 4 < S.runScore G hG ω (S.word m) (m * S.ρ) := by
    unfold bar; linarith [hw.1]
  refine ⟨⟨?_, fun j _ ↦ ?_, fun j _ he ↦ ?_⟩, hrival, hbar⟩
  · rw [focusGuard, focus_guard]
    refine le_min ?_ ?_
    · have := S.aware G hG hc (S.word m) ht
      change 0 ≤ mindActivity ((S.run G hG ω).state (m * S.ρ)) (S.word m) - S.α
      linarith
    · change 0 ≤ S.runScore G hG ω (S.word m) (m * S.ρ) - S.bar
      linarith
  · rw [focusScore, focus_score, focus_score]
    change S.runScore G hG ω j (m * S.ρ) ≤ S.runScore G hG ω (S.word m) (m * S.ρ)
    by_cases hj : j = S.word m
    · rw [hj]
    · linarith [hrival j hj]
  · rw [focusScore, focus_score, focus_score] at he
    change S.runScore G hG ω j (m * S.ρ) = S.runScore G hG ω (S.word m) (m * S.ρ) at he
    by_cases hj : j = S.word m
    · rw [hj]
    · linarith [hrival j hj]

/-- **The prescribed schedule, natively.** On the corridor event the `m`-th focus event of the
actual run selects the prescribed winner at `mρ`, for every `m ≤ ms`. -/
theorem schedule_events {ω : Ω} (hc : S.Corridor G hG ω) (m : Fin (S.ms + 1)) :
    (S.run G hG ω).event true m = some (m * S.ρ, S.word m) := by
  set R := S.run G hG ω
  set H : ℝ≥0 := ⟨S.horizon, S.horizon_pos.le⟩
  have hp := S.run_pause G hG ω
  have hfin : ∀ n : ℕ, (hn : n ≤ S.ms) →
      ((R.native H true).search n).event = some (n * S.ρ, S.word ⟨n, Nat.lt_succ_of_le hn⟩) := by
    intro n hn
    induction n with
    | zero =>
      have hw := (S.winner G hG hc ⟨0, Nat.zero_lt_succ _⟩).1
      simp only [Nat.cast_zero, zero_mul] at hw ⊢
      exact event_of_wins_at (R.native H true) (R.native H true).initial_release
        S.horizon_pos.le hw
    | succ n ih =>
      have hprev := ih (Nat.le_of_succ_le hn)
      have hr : (R.native H true).release (n + 1) = ((n + 1 : ℕ) : ℝ) * S.ρ := by
        rw [(R.native H true).next_release n _ _ hprev, hp]; push_cast; ring
      have hw := (S.winner G hG hc ⟨n + 1, Nat.lt_succ_of_le hn⟩).1
      have hle : ((n + 1 : ℕ) : ℝ) * S.ρ ≤ (H : ℝ) := by
        have := S.release_le (m := ⟨n + 1, Nat.lt_succ_of_le hn⟩)
        change ((n + 1 : ℕ) : ℝ) * S.ρ ≤ S.horizon
        simpa using this
      exact event_of_wins_at (R.native H true) hr hle hw
  have := event_of_native R (hfin m (Nat.lt_succ_iff.mp m.2))
  simpa using this

end Schedule

end
end MindFormal.A1029AttentionTiming

/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Stage
import MindFormal.Run.A1043LongRunAttention.Plateau
import MindFormal.Tools.A1043LongRunAttention.Plan
set_option linter.style.header false

/-! Paper 2, long-run attention, (7)–(9) pathwise: the cover block. Stage `k < N` lasts a ramp
`𝔰 = log 4/ν` and a plateau `ρ`; on it the planned innovation of content `k` rises with slope
`νb` and every other falls with slope `νb`. If the run starts the block with every activity at
most `R` and every actual activity innovation stays within `1` of its plan, then `k` is IV's
qualifying winner throughout stage `k`'s plateau, so it is natively selected there: the block
visits every content. `b` pays for the awareness bar `α`, the attention bar `ι`, the value read's
bound `J` and the block's accumulated innovation errors. Nothing is assumed of values, links,
input or actions. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set A1029AttentionTiming
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The ramp `𝔰 = log 4/ν`. -/
def ramp (ν : ℝ) : ℝ := Real.log 4 / ν

/-- The cover amplitude `b`, for start bound `R`, target bound `T⁺`, value-read bound `J`,
bars `α, ι` and `N` contents. -/
def coverAmp (R Tp Fb α ι : ℝ) (N : ℕ) : ℝ :=
  R + 4 * Tp + 4 * N + 4 / 3 * (|α| + |ι| + 2 * Fb + 8) + 1

/-- Stage `k`'s sign for content `i`. -/
def coverDir {N : ℕ} (k : ℕ) (i : Fin N) : ℝ := if (i : ℕ) = k then 1 else -1

/-- The cover plan for content `i`. -/
def coverPath (ν ρ b : ℝ) (N : ℕ) (i : Fin N) : ℝ → ℝ :=
  planPath ν (ramp ν + ρ) N (fun _ ↦ b) (fun k ↦ coverDir k i)

theorem exp_ramp {ν : ℝ} (hν : 0 < ν) : Real.exp (-ν * ramp ν) = 1 / 4 := by
  unfold ramp
  rw [show -ν * (Real.log 4 / ν) = -Real.log 4 by field_simp, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

theorem ramp_pos {ν : ℝ} (hν : 0 < ν) : 0 < ramp ν :=
  div_pos (Real.log_pos (by norm_num)) hν

/-- The score of content `l` on the run is its activity plus the value read. -/
theorem score_eq (G : PhysicalGlobalData N n T Λ) (F : (Fin n → T → ℝ) → ℝ)
    (hY : ∀ z, G.reads.attention z = z.val.1 + F z.val.2) (t : ℝ) (l : Fin N) :
    focusScore G t l = mindActivity (G.state t) l + F (mindValue (G.state t) l) := by
  rw [focusScore, focus_score, hY]
  rfl

theorem guard_eq (G : PhysicalGlobalData N n T Λ) (F : (Fin n → T → ℝ) → ℝ)
    (hY : ∀ z, G.reads.attention z = z.val.1 + F z.val.2) (t : ℝ) (l : Fin N) :
    focusGuard G t l = min (mindActivity (G.state t) l - G.reads.awarenessBar)
      (mindActivity (G.state t) l + F (mindValue (G.state t) l) - G.reads.attentionBar) := by
  rw [focusGuard, focus_guard, hY]
  rfl

/-- **Dominance makes the winner.** If `j` clears the awareness and attention bars and its score
exceeds every other content's, it is IV's qualifying winner. -/
theorem dominant_wins (G : PhysicalGlobalData N n T Λ) (F : (Fin n → T → ℝ) → ℝ)
    (hY : ∀ z, G.reads.attention z = z.val.1 + F z.val.2) (t : ℝ) (j : Fin N)
    (hα : G.reads.awarenessBar ≤ mindActivity (G.state t) j)
    (hι : G.reads.attentionBar ≤ mindActivity (G.state t) j + F (mindValue (G.state t) j))
    (hgap : ∀ l, l ≠ j → mindActivity (G.state t) l + F (mindValue (G.state t) l) <
      mindActivity (G.state t) j + F (mindValue (G.state t) j)) :
    NativeWinner (focusGuard G t) (focusScore G t) j := by
  refine ⟨?_, fun l _ ↦ ?_, fun l _ he ↦ ?_⟩
  · rw [guard_eq G F hY]; exact le_min (by linarith) (by linarith)
  · rw [score_eq G F hY, score_eq G F hY]
    by_cases h : l = j
    · rw [h]
    · exact (hgap l h).le
  · rw [score_eq G F hY, score_eq G F hY] at he
    by_cases h : l = j
    · rw [h]
    · exact absurd he (hgap l h).ne

/-- **The cover block visits every content.** -/
theorem cover_pathwise (G : PhysicalGlobalData N n T Λ) (F : (Fin n → T → ℝ) → ℝ) {Fb : ℝ}
    (hY : ∀ z, G.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb) {s R : ℝ}
    (hs : 0 ≤ s) (hR : 0 ≤ R) (hx : ∀ i, mindActivity (G.state s) i ≤ R)
    (hξ : ∀ i, ∀ r ∈ Icc s (s + N * (ramp G.data.activity.ν + G.pause true)),
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver s.toNNReal (.inr (.inl i)) -
        coverPath G.data.activity.ν (G.pause true)
          (coverAmp R (1 - G.data.activity.g) Fb G.reads.awarenessBar G.reads.attentionBar N)
            N i (r - s)| ≤ 1) :
    ∀ j : Fin N, ∃ k t, G.event true k = some (t, j) ∧
      t ∈ Icc s (s + N * (ramp G.data.activity.ν + G.pause true)) := by
  set ν := G.data.activity.ν
  set ρ := G.pause true
  set Tp := 1 - G.data.activity.g
  set α := G.reads.awarenessBar
  set ι := G.reads.attentionBar
  set b := coverAmp R Tp Fb α ι N
  set σ := ramp ν
  set d := σ + ρ
  have hν : 0 < ν := G.data.activity.ν_pos
  have hρ : 0 < ρ := G.pause_pos true
  have hσ : 0 < σ := ramp_pos hν
  have hd : 0 < d := by positivity
  have hTp : 0 < Tp := by simp only [Tp]; linarith [G.data.activity.g_lt_one]
  have hFb : 0 ≤ Fb := (abs_nonneg _).trans (hF 0)
  have hb0 : 0 ≤ b := by
    simp only [b, coverAmp]; positivity
  set a : ℕ → ℝ := fun k ↦ s + k * d
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ by simp only [a]; positivity
  have hstage : ∀ k (hk : k < N), ∀ i, ∀ r ∈ Icc (a k) (a k + d),
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver (a k).toNNReal (.inr (.inl i)) -
        stageSign ⟨k, hk⟩ i * (ν * b) * (r - a k)| ≤ 2 := by
    intro k hk i r hr
    have hNd : (k : ℝ) * d + d ≤ N * d := by
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      nlinarith
    have hr1 := hξ i r ⟨by simp only [a] at hr; nlinarith [hr.1, hd],
      by simp only [a] at hr; linarith [hr.2]⟩
    have hr2 := hξ i (a k) ⟨by simp only [a]; nlinarith [hd], by simp only [a]; nlinarith⟩
    have hstep := planPath_step (ν := ν) hd.le hk (fun _ ↦ b) (fun k' ↦ coverDir k' i)
      (v := r - a k) (by linarith [hr.1]) (by linarith [hr.2])
    have he1 : (k : ℝ) * d + (r - a k) = r - s := by simp only [a]; ring
    have he2 : (k : ℝ) * d = a k - s := by simp only [a]; ring
    rw [he1, he2] at hstep
    have hsign : stageSign ⟨k, hk⟩ i * (ν * b) = ν * b * coverDir k i := by
      unfold stageSign coverDir
      by_cases h : (i : ℕ) = k
      · have : i = ⟨k, hk⟩ := Fin.ext h
        simp [this]
      · have : i ≠ ⟨k, hk⟩ := fun h' ↦ h (by rw [h'])
        simp [this, h]
    rw [hsign]
    change |_ - _ - coverPath ν ρ b N i (r - s)| ≤ 1 at hr1
    change |_ - _ - coverPath ν ρ b N i (a k - s)| ≤ 1 at hr2
    unfold coverPath at hr1 hr2
    have : G.driver r.toNNReal (.inr (.inl i)) - G.driver (a k).toNNReal (.inr (.inl i)) -
        ν * b * coverDir k i * (r - a k) =
      (G.driver r.toNNReal (.inr (.inl i)) - G.driver s.toNNReal (.inr (.inl i)) -
          planPath ν (ramp ν + ρ) N (fun _ ↦ b) (fun k' ↦ coverDir k' i) (r - s)) -
        (G.driver (a k).toNNReal (.inr (.inl i)) - G.driver s.toNNReal (.inr (.inl i)) -
          planPath ν (ramp ν + ρ) N (fun _ ↦ b) (fun k' ↦ coverDir k' i) (a k - s)) := by
      rw [← hstep]; ring
    rw [this]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hr1 hr2
      _ = 2 := by norm_num
  set M : ℕ → ℝ := fun k ↦ max R (Tp + b) + 4 * k
  have hMge : ∀ k, Tp + b ≤ M k := fun k ↦ by
    simp only [M]
    have := le_max_right R (Tp + b)
    have : (0 : ℝ) ≤ 4 * k := by positivity
    linarith
  have hbound : ∀ k, k ≤ N → ∀ i, mindActivity (G.state (a k)) i ≤ M k := by
    intro k
    induction k with
    | zero =>
      intro _ i
      simp only [a, M, Nat.cast_zero, zero_mul, add_zero, mul_zero]
      exact (hx i).trans (le_max_left _ _)
    | succ k ih =>
      intro hk i
      have hk' : k < N := by omega
      have h := (stage_bounds G (ha0 k) hb0 (by norm_num : (0 : ℝ) ≤ 2) ⟨k, hk'⟩
        (ih hk'.le) (hstage k hk') (u := d) ⟨hd.le, le_rfl⟩).2.2 i
      have hak : a k + d = a (k + 1) := by simp only [a]; push_cast; ring
      rw [hak, max_eq_left (hMge k)] at h
      simp only [M] at h ⊢
      push_cast
      linarith
  have hMmax : ∀ k, k ≤ N → M k ≤ R + Tp + b + 4 * N := by
    intro k hk
    simp only [M]
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    have : max R (Tp + b) ≤ R + (Tp + b) := max_le (by linarith) (by linarith)
    linarith
  intro j
  have hj := j.isLt
  set k := (j : ℕ)
  have hjk : (⟨k, hj⟩ : Fin N) = j := rfl
  have hwin : ∀ t ∈ Icc (a k + σ) (a k + σ + ρ),
      NativeWinner (focusGuard G t) (focusScore G t) j := by
    intro t ht
    set u := t - a k
    have hu : u ∈ Icc 0 d :=
      ⟨by simp only [u]; linarith [ht.1], by simp only [u, d]; linarith [ht.2]⟩
    have hb := stage_bounds G (ha0 k) hb0 (by norm_num : (0 : ℝ) ≤ 2) ⟨k, hj⟩
      (hbound k hj.le) (hstage k hj) hu
    have hat : a k + u = t := by simp only [u]; ring
    rw [hat] at hb
    obtain ⟨hlow, hoth, -⟩ := hb
    rw [hjk] at hlow hoth
    have he : Real.exp (-ν * u) ≤ 1 / 4 := by
      rw [← exp_ramp hν]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have he0 := Real.exp_pos (-ν * u)
    have hxj : 3 / 4 * b - 4 ≤ mindActivity (G.state t) j := by nlinarith
    have hxl : ∀ l, l ≠ j → mindActivity (G.state t) l ≤ 4 := by
      intro l hl
      have h := hoth l hl
      have hMk := hMmax k hj.le
      have hMk' := hMge k
      have hneg : Tp - b + (M k - (Tp - b)) * Real.exp (-ν * u) ≤ 0 := by
        have h1 : (M k - (Tp - b)) * Real.exp (-ν * u) ≤ (M k - (Tp - b)) * (1 / 4) :=
          mul_le_mul_of_nonneg_left he (by linarith)
        have : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
        simp only [b, coverAmp] at h1 hMk ⊢
        nlinarith [abs_nonneg α, abs_nonneg ι]
      rw [max_eq_right hneg] at h
      linarith
    have hFj := abs_le.mp (hF (mindValue (G.state t) j))
    refine dominant_wins G F hY t j ?_ ?_ fun l hl ↦ ?_
    · have := le_abs_self α
      simp only [b, coverAmp] at hxj
      nlinarith [abs_nonneg ι, (Nat.cast_nonneg N : (0 : ℝ) ≤ N), hR]
    · have := le_abs_self ι
      simp only [b, coverAmp] at hxj
      nlinarith [abs_nonneg α, (Nat.cast_nonneg N : (0 : ℝ) ≤ N), hR]
    · have hFl := abs_le.mp (hF (mindValue (G.state t) l))
      have := hxl l hl
      simp only [b, coverAmp] at hxj
      nlinarith [abs_nonneg α, abs_nonneg ι, (Nat.cast_nonneg N : (0 : ℝ) ≤ N), hR]
  obtain ⟨m, t, he, ht⟩ := plateau_select G (by linarith [ha0 k]) hwin
  have hsa : s ≤ a k := by
    simp only [a]; have : 0 ≤ (k : ℝ) * d := by positivity
    linarith
  refine ⟨m, t, he, ⟨by linarith [ht.1, hσ.le], ?_⟩⟩
  have : a k + σ + ρ = s + ((k : ℝ) + 1) * d := by simp only [a, d]; ring
  have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hj
  nlinarith [ht.2]

end
end MindFormal.A1043LongRunAttention

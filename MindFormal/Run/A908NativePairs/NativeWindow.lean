import MindFormal.Run.ScoreCorridor
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false

/-! Native single-release windows on any actual run. If at time zero one
content qualifies for IV and strictly out-scores every other qualified
content, the actual first IV search selects it at zero; within one pause
its half-open pulse is one and every other pulse is zero. With every
activity positive the zero-floor push is inactive, so each coordinate is
its start plus its full drift integral plus its original innovation. -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The actual first IV search selects a strictly dominant qualified label at zero. -/
theorem native_first_at_zero (G : PhysicalGlobalData N n T Λ) {H : ℝ} (hH : 0 ≤ H) (w : Fin N)
    (hq : 0 ≤ G.reads.guards true (G.realPath 0) w)
    (hd : ∀ j, j ≠ w → 0 ≤ G.reads.guards true (G.realPath 0) j →
      G.reads.scores true (G.realPath 0) j < G.reads.scores true (G.realPath 0) w) :
    ((G.native H true).search 0).event = some (0, w) := by
  have hr0 : (G.native H true).release 0 = 0 := (G.native H true).initial_release
  obtain ⟨t, ht, he⟩ := native_first_certificate ((G.native H true).search 0) w
    (L := 0) (U := 0) (by rw [hr0]) hH
    (fun t ht ht' _ ↦ by rw [hr0] at ht; linarith)
    hq
    (fun t ht j hj hjq ↦ by
      have h0 : t = 0 := le_antisymm ht.2 ht.1
      subst h0
      exact ⟨hq, hd j hj hjq⟩)
  rwa [le_antisymm ht.2 ht.1] at he

/-- Within one pause of an event at zero, its label's pulse is one and every
other label's is zero. -/
theorem native_single_window {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) {w : Fin N}
    (he : (S.search 0).event = some (0, w)) {t : ℝ} (ht : 0 ≤ t) (htp : t < pause) :
    nativeFocusPulse S t w = 1 ∧ ∀ j, j ≠ w → nativeFocusPulse S t j = 0 := by
  classical
  constructor
  · unfold nativeFocusPulse
    exact ite_eq_left ⟨0, 0, he, ht, by linarith⟩
  · intro j hj
    unfold nativeFocusPulse
    apply ite_eq_right
    rintro ⟨k, s, hk, hst, _⟩
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      rw [he] at hk
      exact hj (Prod.mk.inj (Option.some.inj hk)).2.symm
    · have hlow := native_event_time_lower S k s j hk
      have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      nlinarith [S.positive_pause]

/-- With every activity positive on [0,t], each coordinate is its start
plus its full drift integral plus its original innovation. -/
theorem coordinate_of_positive (G : PhysicalGlobalData N n T Λ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ i, ∀ s ∈ Icc 0 t, 0 < mindActivity (G.state s) i)
    (c : CoordinateIndex (Fin N) n T Λ) :
    G.state t c = G.state 0 c +
      (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c) +
        G.driver t.toNNReal c := by
  have he := physicalGlobal_coordinate_equation G t ht c
  rw [he]
  rcases c with _ | i | _
  · simp
  · have hf := physicalGlobal_reflection_field G i
    have hp : G.realPush t i = 0 := by
      rw [← hf.2.2.2 0 t le_rfl ht (hpos i), hf.1]
    simp [hp]
  · simp

/-- The increment bound: drift at most K on [0,t] and innovation at most b. -/
theorem increment_of_positive (G : PhysicalGlobalData N n T Λ) {t K b : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ i, ∀ s ∈ Icc 0 t, 0 < mindActivity (G.state s) i)
    (c : CoordinateIndex (Fin N) n T Λ)
    (hK : ∀ s ∈ Icc 0 t, |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ K)
    (hb : |G.driver t.toNNReal c| ≤ b) :
    |G.state t c - G.state 0 c| ≤ K * t + b := by
  rw [coordinate_of_positive G ht hpos c]
  have hI : ‖∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c‖ ≤
      K * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs ↦ by
      rw [uIoc_of_le ht] at hs
      rw [Real.norm_eq_abs]; exact hK s ⟨hs.1.le, hs.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hI
  have := abs_add_le (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s)
    (G.state s) c) (G.driver t.toNNReal c)
  have e : G.state 0 c + (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s)
      (G.state s) c) + G.driver t.toNNReal c - G.state 0 c =
      (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c) +
        G.driver t.toNNReal c := by ring
  rw [e]
  linarith

end
end MindFormal.A908NativePairs

import MindFormal.Chapters.Ch10.ResponseAlgebra
import MindFormal.Equations.NativeComparison
set_option linter.style.header false

/-! Completed held races. Rivals may have no finite hit, and equality is
resolved by the original native priority, rather than an added decoder. -/
namespace MindFormal.Logic
noncomputable section
open Set

theorem completed_winner {N : ℕ} {ν g b P H : ℝ} (z : Fin N → ℝ)
    (hν : 0 < ν) (hb : 0 < b) (hP : 0 < P) (w : Fin N)
    (priority : ∀ j, j ≠ w → j < w)
    (S : NativeSearch
      (fun t j ↦ referenceActivity ν (max (z j / P - g) 0) 0 t - b)
      (fun t j ↦ referenceActivity ν (max (z j / P - g) 0) 0 t) 0 H)
    {t : ℝ} {i : Fin N} (hit : S.event = some (t, i)) :
    i = w ↔ (∀ j, j ≠ w → z j < z w) ∧ b < max (z w / P - g) 0 := by
  have ha := S.attained t i hit
  have hcontact := native_guard_contact S i hit (by
    intro j
    simp only [referenceActivity_zero, zero_sub]
    linarith)
  have hi : referenceActivity ν (max (z i / P - g) 0) 0 t = b :=
    sub_eq_zero.mp hcontact.1
  have ht : 0 < t := by
    by_contra hn
    have he : t = 0 := le_antisymm (le_of_not_gt hn) ha.1
    rw [he, referenceActivity_zero] at hi
    linarith
  have hd : 0 < 1 - Real.exp (-ν * t) := by
    have : Real.exp (-ν * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have form (j : Fin N) : referenceActivity ν (max (z j / P - g) 0) 0 t =
      max (z j / P - g) 0 * (1 - Real.exp (-ν * t)) := by
    unfold referenceActivity
    ring
  have hreach : b < max (z i / P - g) 0 := by
    by_contra hn
    have h := no_finite_arrival hν hb (le_of_not_gt hn) ha.1
    exact (ne_of_lt h) hi
  constructor
  · intro he
    subst i
    refine ⟨?_, hreach⟩
    intro j hj
    by_contra hn
    have hz : z w ≤ z j := le_of_not_gt hn
    have hT : max (z w / P - g) 0 ≤ max (z j / P - g) 0 :=
      max_le_max (sub_le_sub_right ((div_le_div_iff_of_pos_right hP).mpr hz) g) le_rfl
    have hs : referenceActivity ν (max (z w / P - g) 0) 0 t ≤
        referenceActivity ν (max (z j / P - g) 0) 0 t := by
      rw [form, form]
      exact mul_le_mul_of_nonneg_right hT hd.le
    have hq : 0 ≤ referenceActivity ν (max (z j / P - g) 0) 0 t - b := by
      linarith
    have hm := S.maximal t w hit j hq
    have heq := le_antisymm hm hs
    have hp := S.priority t w hit j hq heq
    exact (not_le_of_gt (priority j hj)) hp
  · rintro ⟨hz, hw⟩
    by_contra hn
    have hzraw : z i / P - g < z w / P - g :=
      sub_lt_sub_right ((div_lt_div_iff_of_pos_right hP).mpr (hz i hn)) g
    have hpos : 0 < max (z w / P - g) 0 := hb.trans hw
    have hT : max (z i / P - g) 0 < max (z w / P - g) 0 := by
      have hraw : 0 < z w / P - g := by
        rcases lt_max_iff.mp hpos with h | h
        · exact h
        · linarith
      rw [max_eq_left hraw.le]
      exact max_lt_iff.mpr ⟨hzraw, hraw⟩
    have hs : referenceActivity ν (max (z i / P - g) 0) 0 t <
        referenceActivity ν (max (z w / P - g) 0) 0 t := by
      rw [form, form]
      exact mul_lt_mul_of_pos_right hT hd
    have hq : 0 ≤ referenceActivity ν (max (z w / P - g) 0) 0 t - b := by
      linarith
    exact (not_lt_of_ge (S.maximal t i hit w hq)) hs

/-- Apply the completed comparison to held activity equations and the
original affine score. Subtracting the common offset preserves every native
event, maximum and priority comparison. -/
theorem held_completed_winner {N : ℕ} {ν g bar o P H : ℝ} (z : Fin N → ℝ)
    (x : Fin N → ℝ → ℝ) (score : ℝ → Fin N → ℝ)
    (h_target : ∀ j, ReferenceEquation ν (max (z j / P - g) 0) (x j))
    (h_start : ∀ j, x j 0 = 0)
    (h_read_offset : ∀ t j, score t j = x j t + o)
    (hν : 0 < ν) (hb : 0 < bar - o) (hP : 0 < P) (w : Fin N)
    (priority : ∀ j, j ≠ w → j < w)
    (S : NativeSearch (fun t j ↦ score t j - bar) score 0 H)
    {t : ℝ} {i : Fin N} (hit : S.event = some (t, i)) :
    i = w ↔ (∀ j, j ≠ w → z j < z w) ∧ bar - o < max (z w / P - g) 0 := by
  let f := fun t j ↦ referenceActivity ν (max (z j / P - g) 0) 0 t
  have hs (t : ℝ) (j : Fin N) : score t j = f t j + o := by
    rw [h_read_offset, held_solution ν _ _ (h_target j), h_start]
  have hg (t : ℝ) (j : Fin N) : score t j - bar = f t j - (bar - o) := by
    rw [hs]
    ring
  let S' : NativeSearch (fun t j ↦ f t j - (bar - o)) f 0 H := {
    continuous_guard := by simpa only [hg] using S.continuous_guard
    event := S.event
    attained := by intro t i h; simpa only [hg] using S.attained t i h
    earliest := by intro t i h s h0 hst j; simpa only [hg] using S.earliest t i h s h0 hst j
    maximal := by
      intro t i h j hj
      have hm := S.maximal t i h j (by simpa only [hg] using hj)
      simpa only [hs, add_le_add_iff_right] using hm
    priority := by
      intro t i h j hj he
      exact S.priority t i h j (by simpa only [hg] using hj)
        (by simpa only [hs, add_left_inj] using he)
    deferred := by intro h t ht j; simpa only [hg] using S.deferred h t ht j }
  exact completed_winner z hν hb hP w priority S' hit

/-- The completed GI3.2 iff on the original held, affine-read search.
Only the selected report must have a finite hit; rejection may be subbar. -/
theorem completed_belief_cutoff {ν g bar o σ Z N R χ Q H : ℝ}
    (x : Fin 2 → ℝ → ℝ) (score : ℝ → Fin 2 → ℝ)
    (h_target : ∀ j, ReferenceEquation ν
      (max ((![N, Z + χ] j) / (σ + Z + χ + N + R + Q) - g) 0) (x j))
    (h_start : ∀ j, x j 0 = 0)
    (h_read_offset : ∀ t j, score t j = x j t + o)
    (hν : 0 < ν) (hb : 0 < bar - o) (hθ : g + (bar - o) < 1)
    (hP : 0 < σ + Z + χ + N + R + Q)
    (S : NativeSearch (fun t j ↦ score t j - bar) score 0 H)
    {t : ℝ} {i : Fin 2} (hit : S.event = some (t, i)) :
    (i = 1 ↔ N < Z + χ ∧ g + (bar - o) < (Z + χ) / (σ + Z + χ + N + R + Q)) ∧
    (i = 1 ↔ max (N - χ)
      ((g + (bar - o)) * (σ + N + R + Q) / (1 - (g + (bar - o))) - χ) < Z) := by
  have hc := held_completed_winner ![N, Z + χ] x score h_target h_start
    h_read_offset hν hb hP (1 : Fin 2) (by intro j hj; fin_cases j <;> simp_all) S hit
  have hj : (∀ j : Fin 2, j ≠ 1 → ![N, Z + χ] j < Z + χ) ↔ N < Z + χ := by
    simp [Fin.forall_fin_succ]
  have ht : (bar - o < max ((Z + χ) / (σ + Z + χ + N + R + Q) - g) 0) ↔
      g + (bar - o) < (Z + χ) / (σ + Z + χ + N + R + Q) := by
    rw [lt_max_iff]
    constructor
    · rintro (h | h) <;> linarith
    · intro h; exact Or.inl (by linarith)
  change i = 1 ↔ (∀ j : Fin 2, j ≠ 1 → ![N, Z + χ] j < Z + χ) ∧
    bar - o < max ((Z + χ) / (σ + Z + χ + N + R + Q) - g) 0 at hc
  rw [hj, ht] at hc
  exact ⟨hc, hc.trans (belief_cutoff hθ hP)⟩

/-- GI1.4's pending-act logic on the original search. The score tests are
needed only up to the first actual event; no post-return score is tested.
This lemma does not derive those score tests from the moving state. -/
theorem pending_first_window {N : ℕ} {g f : ℝ → Fin N → ℝ} {r L U H : ℝ}
    (S : NativeSearch g f r H) (w : Fin N)
    (hL : r ≤ L) (hU : L ≤ U) (hH : U ≤ H)
    (before : ∀ t ∈ Ico r L,
      (∀ s i, S.event = some (s, i) → t ≤ s) → ∀ j, g t j < 0)
    (rivals : ∀ t ∈ Icc r U,
      (∀ s i, S.event = some (s, i) → t ≤ s) → ∀ j, j ≠ w → g t j < 0)
    (ready : (∀ s i, S.event = some (s, i) → U ≤ s) → 0 ≤ g U w) :
    ∃ t ∈ Icc L U, S.event = some (t, w) := by
  cases he : S.event with
  | none =>
    have hp : ∀ s i, S.event = some (s, i) → U ≤ s := by
      intro s i hs
      rw [he] at hs
      cases hs
    exact False.elim ((not_lt_of_ge (ready hp))
      (S.deferred he U ⟨hL.trans hU, hH⟩ w))
  | some p =>
    rcases p with ⟨t, i⟩
    have ha := S.attained t i he
    have unique : ∀ s j, S.event = some (s, j) → s = t := by
      intro s j hs
      exact congrArg Prod.fst (Option.some.inj (hs.symm.trans he))
    have pending : ∀ s j, S.event = some (s, j) → t ≤ s := by
      intro s j hs
      rw [unique s j hs]
    have htU : t ≤ U := by
      by_contra hn
      have hp : ∀ s j, S.event = some (s, j) → U ≤ s := by
        intro s j hs
        rw [unique s j hs]
        exact le_of_lt (lt_of_not_ge hn)
      exact (not_lt_of_ge (ready hp))
        (S.earliest t i he U (hL.trans hU) (lt_of_not_ge hn) w)
    have hLt : L ≤ t := by
      by_contra hn
      exact (not_lt_of_ge ha.2.2)
        (before t ⟨ha.1, lt_of_not_ge hn⟩ pending i)
    have hi : i = w := by
      by_contra hn
      exact (not_lt_of_ge ha.2.2) (rivals t ⟨ha.1, htU⟩ pending i hn)
    exact ⟨t, ⟨hLt, htU⟩, congrArg (fun j ↦ some (t, j)) hi⟩

end
end MindFormal.Logic

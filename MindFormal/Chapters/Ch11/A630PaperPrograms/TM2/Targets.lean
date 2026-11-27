import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Preparation
import MindFormal.Chapters.Ch10.L82.PrimitiveRaw

set_option linter.style.header false

namespace MindFormal.A630TM2
noncomputable section
open Set Logic.L82.Paper
open scoped BigOperators
attribute [local instance] Classical.decEq
variable {N : ℕ}

theorem computational_raw_discrepancy (P : Parameters N)
    (u q : Fin N → ℝ) (s : PhysicalState N 2 Unit Unit) {K : ℝ}
    (hK : 0 ≤ K) (hu : ∀ i, 0 ≤ u i) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (hx : ∀ i, mindActivity s.val i ≤ 2)
    (hr : ∀ i, mindTrace s.val i () ≤ 2)
    (hW : ∀ i j, |mindRelation s.val i j| ≤ 2 * K) (i : Fin N) :
    |rawInput (fun j ↦ P.mind.drive (u j) (q j) (mindValue s.val j))
      (fun j ↦ P.mind.residue (mindTrace s.val j)) (mindRelation s.val)
      (mindActivity s.val) i - sensoryGain N * u i| ≤ 4 * N * K + 5 * P.χ := by
  have hd := computational_drive_bounds N P.χ_pos.le (hu i) (hq i) (mindValue s.val i)
  have hs := row_prediction_bound hK (mindRelation s.val i) (mindActivity s.val) (hW i)
    (fun j ↦ by rw [abs_of_nonneg (s.property.1 j)]; exact hx j)
  have hres : 0 ≤ P.χ * mindTrace s.val i () ∧ P.χ * mindTrace s.val i () ≤ 2 * P.χ := by
    have hnon := s.property.2 i ()
    constructor
    · exact mul_nonneg P.χ_pos.le hnon
    · nlinarith [hr i]
  change |computationalDrive N P.χ (u i) (q i) (mindValue s.val i)+
    P.χ * mindTrace s.val i () + (∑ j, mindRelation s.val i j * mindActivity s.val j)-
      sensoryGain N * u i| ≤ _
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩

theorem pool_from_raw (foreground : Finset (Fin N)) (hl : 1 ≤ foreground.card)
    (hu : foreground.card ≤ 1) (raw : Fin N → ℝ)
    (hraw : ∀ i, |raw i - bareSignal foreground i| < 1 / 4) :
    (∀ i, 0 < raw i) ∧
      1 + 5 * (N : ℝ) - (N : ℝ) / 4 ≤ pool 1 raw ∧
      pool 1 raw ≤ 1 + 5 * (N : ℝ) + (N : ℝ) / 4 := by
  have hc : foreground.card = 1 := by omega
  have hb : (∑ i, bareSignal foreground i) = 5 * (N : ℝ) := by
    rw [bare_signal_sum, hc]
    push_cast
    ring
  have hpos (i : Fin N) : 0 < raw i := by
    have hd := (abs_lt.mp (hraw i)).1
    have he : 1 ≤ bareSignal foreground i := by
      unfold bareSignal foregroundRaw
      split_ifs <;> nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith
  have hs : |(∑ i, raw i) - (∑ i, bareSignal foreground i)| ≤ (N : ℝ) / 4 := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : Fin N, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hraw i).le
      _ = _ := by simp; ring
  refine ⟨hpos, ?_, ?_⟩
  all_goals unfold pool; rw [hb] at hs; linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]

theorem fraction_rooms {n : ℝ} (hn : 4 ≤ n) :
    2 * activityRoom n < 3 / (23 * n) - activityFloor n ∧
    0 < 5 / (19 * n) - activityFloor n ∧
    5 / (19 * n) - activityFloor n < 11 / 100 ∧
    65 / 100 < 16 / 23 - activityFloor n := by
  have hn0 : 0 < n := by linarith
  have hg := floor_upper hn
  dsimp [activityRoom, activityFloor] at *
  constructor
  · field_simp
    nlinarith
  constructor
  · field_simp
    nlinarith
  constructor
  · field_simp
    nlinarith
  · linarith

/-- All three displayed TM2.3 fractional estimates, before the later
activity comparison. The complete pool includes every positive raw input. -/
theorem all_target_fractions (foreground : Finset (Fin N)) (hN : (4 : ℝ) ≤ N)
    (hl : 1 ≤ foreground.card) (hu : foreground.card ≤ 1)
    (raw : Fin N → ℝ) (hraw : ∀ i, |raw i - bareSignal foreground i| < 1 / 4) :
    (∀ i, 3 / (23 * N) - activityFloor N < normalizedTarget 1 (activityFloor N) raw i) ∧
    (∀ i ∈ foreground,
      16 / 23 - activityFloor N < normalizedTarget 1 (activityFloor N) raw i) ∧
    (∀ i, i ∉ foreground →
      normalizedTarget 1 (activityFloor N) raw i < 5 / (19 * N) - activityFloor N) := by
  have hp := pool_from_raw foreground hl hu raw hraw
  have hpool := full_pool_bounds hN hp.2.1 hp.2.2
  have hn0 : (0 : ℝ) < N := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hbare : (1 : ℝ) ≤ bareSignal foreground i := by
      unfold bareSignal foregroundRaw
      split_ifs <;> nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hri : (3 / 4 : ℝ) < raw i := by linarith [(abs_lt.mp (hraw i)).1]
    have he : (3 / (23 * (N : ℝ))) * ((23 / 4) * N) = 3 / 4 := by field_simp
    have hs : 3 / (23 * (N : ℝ)) < raw i / pool 1 raw := by
      apply (lt_div_iff₀ hpool.1).mpr
      have hm := mul_le_mul_of_nonneg_left hpool.2.2
        (by positivity : 0 ≤ 3 / (23 * (N : ℝ)))
      linarith
    exact (sub_lt_sub_right hs _).trans_le (le_max_left _ _)
  · intro i hi
    have hri : 4 * (N : ℝ) < raw i := by
      have hd := (abs_lt.mp (hraw i)).1
      simp only [bareSignal, hi, ite_true, foregroundRaw] at hd
      linarith
    have hs : (16 / 23 : ℝ) < raw i / pool 1 raw := by
      apply (lt_div_iff₀ hpool.1).mpr
      linarith [hpool.2.2]
    exact (sub_lt_sub_right hs _).trans_le (le_max_left _ _)
  · intro i hi
    have hri : raw i < 5 / 4 := by
      have hd := (abs_lt.mp (hraw i)).2
      simp only [bareSignal, hi, ite_false] at hd
      linarith
    have he : (5 / (19 * (N : ℝ))) * ((19 / 4) * N) = 5 / 4 := by field_simp
    have hs : raw i / pool 1 raw < 5 / (19 * (N : ℝ)) := by
      apply (div_lt_iff₀ hpool.1).mpr
      have hm := mul_le_mul_of_nonneg_left hpool.2.1
        (by positivity : 0 ≤ 5 / (19 * (N : ℝ)))
      linarith
    exact max_lt_iff.mpr ⟨sub_lt_sub_right hs _, (fraction_rooms hN).2.1⟩

theorem all_targets_from_raw (foreground : Finset (Fin N)) (hN : (4 : ℝ) ≤ N)
    (hl : 1 ≤ foreground.card) (hu : foreground.card ≤ 1)
    (raw : Fin N → ℝ) (hraw : ∀ i, |raw i - bareSignal foreground i| < 1 / 4) :
    (∀ i, 2 * activityRoom N < normalizedTarget 1 (activityFloor N) raw i) ∧
    (∀ i ∈ foreground, (65 / 100 : ℝ) < normalizedTarget 1 (activityFloor N) raw i) ∧
    (∀ i, i ∉ foreground → normalizedTarget 1 (activityFloor N) raw i < 11 / 100) := by
  have h := all_target_fractions foreground hN hl hu raw hraw
  have hb := fraction_rooms hN
  exact ⟨fun i ↦ hb.1.trans (h.1 i), fun i hi ↦ hb.2.2.2.trans (h.2.1 i hi),
    fun i hi ↦ (h.2.2 i hi).trans hb.2.2.1⟩


theorem actual_fixed_targets (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift) (t : ℝ)
    (foreground : Finset (Fin (n + 4))) (hl : 1 ≤ foreground.card) (hu : foreground.card ≤ 1)
    (hinput : G.input t = sensoryCode n foreground)
    (hx : ∀ i, G.x t i ≤ 2) (hr : ∀ i, G.r t i () ≤ 2)
    (hW : ∀ i j, |G.W t i j| ≤ 2 * preparedRowRadius n) :
    (∀ i, 2 * activityRoom (n + 4) < G.target i t) ∧
      (∀ i ∈ foreground, (65 / 100:ℝ) < G.target i t) ∧
      (∀ i, i∉foreground → G.target i t < 11 / 100) := by
  let P := fixedParameters n
  let raw := fun i ↦ rawInput
    (fun j ↦ P.mind.drive (G.input t j) (G.pulse t j) (mindValue (G.state t) j))
    (fun j ↦ P.mind.residue (mindTrace (G.state t) j))
    (mindRelation (G.state t)) (mindActivity (G.state t)) i
  have hN : (4:ℝ) ≤ n + 4 := by exact_mod_cast (show 4 ≤ n + 4 by omega)
  have hsmall := raw_discrepancy_small hN (prepared_radius_bound n)
    (prepared_read_scale_bounds n).2
  have hunon : ∀ j, 0 ≤ G.input t j := by
    intro j
    rw [hinput]
    exact (sensory_code_bounds n foreground j).1.le
  have hraw (i : Fin (n + 4)) : |raw i - bareSignal foreground i|<1 / 4 := by
    have h := computational_raw_discrepancy P (G.input t) (G.pulse t) (G.realPath t)
      (prepared_radius_positive n).le hunon
      (G.pulse_mem t) hx hr hW i
    change |raw i - sensoryGain (n + 4) * G.input t i| ≤ _ at h
    rw [hinput, code_bare_signal] at h
    apply h.trans_lt
    simpa only [P, fixedParameters, Nat.cast_add, Nat.cast_ofNat] using hsmall
  have hJ : G.J t = raw := by
    funext i
    change G.data.transform.ψ _ = raw i
    rw [hdata]
    change max (raw i) 0 = raw i
    exact max_eq_left (((pool_from_raw foreground hl hu raw hraw).1 i).le)
  have htarg (i : Fin (n + 4)) : G.target i t=
      normalizedTarget 1 (activityFloor (n + 4)) raw i := by
    change normalizedTarget G.data.activity.σ G.data.activity.g (G.J t) i = _
    rw [hJ, hdata]
    change normalizedTarget 1 (activityFloor (↑(n + 4))) raw i = _
    simp only [Nat.cast_add, Nat.cast_ofNat]
  have ht := all_targets_from_raw foreground (by simp) hl hu raw hraw
  simpa only [htarg, Nat.cast_add, Nat.cast_ofNat] using ht

theorem actual_fixed_fractions (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift) (t : ℝ)
    (foreground : Finset (Fin (n + 4))) (hl : 1 ≤ foreground.card) (hu : foreground.card ≤ 1)
    (hinput : G.input t = sensoryCode n foreground)
    (hx : ∀ i, G.x t i ≤ 2) (hr : ∀ i, G.r t i () ≤ 2)
    (hW : ∀ i j, |G.W t i j| ≤ 2 * preparedRowRadius n) :
    (∀ i, 3 / (23 * (n + 4)) - activityFloor (n + 4) < G.target i t) ∧
    (∀ i ∈ foreground, 16 / 23 - activityFloor (n + 4) < G.target i t) ∧
    (∀ i, i ∉ foreground →
      G.target i t < 5 / (19 * (n + 4)) - activityFloor (n + 4)) := by
  let P := fixedParameters n
  let raw := fun i ↦ rawInput
    (fun j ↦ P.mind.drive (G.input t j) (G.pulse t j) (mindValue (G.state t) j))
    (fun j ↦ P.mind.residue (mindTrace (G.state t) j))
    (mindRelation (G.state t)) (mindActivity (G.state t)) i
  have hN : (4:ℝ) ≤ n + 4 := by exact_mod_cast (show 4 ≤ n + 4 by omega)
  have hsmall := raw_discrepancy_small hN (prepared_radius_bound n)
    (prepared_read_scale_bounds n).2
  have hunon : ∀ j, 0 ≤ G.input t j := by
    intro j
    rw [hinput]
    exact (sensory_code_bounds n foreground j).1.le
  have hraw (i : Fin (n + 4)) : |raw i - bareSignal foreground i|<1 / 4 := by
    have h := computational_raw_discrepancy P (G.input t) (G.pulse t) (G.realPath t)
      (prepared_radius_positive n).le hunon
      (G.pulse_mem t) hx hr hW i
    change |raw i - sensoryGain (n + 4) * G.input t i| ≤ _ at h
    rw [hinput, code_bare_signal] at h
    apply h.trans_lt
    simpa only [P, fixedParameters, Nat.cast_add, Nat.cast_ofNat] using hsmall
  have hJ : G.J t = raw := by
    funext i
    change G.data.transform.ψ _ = raw i
    rw [hdata]
    change max (raw i) 0 = raw i
    exact max_eq_left (((pool_from_raw foreground hl hu raw hraw).1 i).le)
  have htarg (i : Fin (n + 4)) : G.target i t=
      normalizedTarget 1 (activityFloor (n + 4)) raw i := by
    change normalizedTarget G.data.activity.σ G.data.activity.g (G.J t) i = _
    rw [hJ, hdata]
    change normalizedTarget 1 (activityFloor (↑(n + 4))) raw i = _
    simp only [Nat.cast_add, Nat.cast_ofNat]
  have ht := all_target_fractions foreground (by simp) hl hu raw hraw
  simpa only [htarg, Nat.cast_add, Nat.cast_ofNat] using ht

end
end MindFormal.A630TM2

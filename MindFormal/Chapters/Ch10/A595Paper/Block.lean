import MindFormal.Chapters.Ch10.A595Paper.Rows

set_option linter.style.header false

/-!
The ordinary CR0 block closes its joint activity/relation stop. A valid local
view may change its foreground at an endpoint; only the one/two-foreground
sensory code is used for these uniform re-entry bounds. Reflection at zero is
retained in the activity convolution estimate. All state arrays continue.
-/
namespace MindFormal.A595Paper
noncomputable section
open Set MeasureTheory
open Logic.L82.Paper

theorem activity_lower_until {N : ℕ} (G : PhysicalGlobalData N 2 Unit Unit)
    {size t : ℝ} (hsize : 4 ≤ size) (ht : t ∈ Icc (0 : ℝ) 1)
    (i : Fin N) (hstart : 3 * activityRoom size / 2 ≤ G.x 0 i)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom size)
    (htarget : ∀ s ∈ Icc 0 t, 2 * activityRoom size ≤ G.target i s) :
    activityRoom size < G.x t i := by
  have hm := room_bounds hsize
  have hν := G.data.activity.ν_pos
  have he1 : Real.exp (-G.data.activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hlo := expConv_mono hν ht.1 hstart intervalIntegrable_const
    (G.target_integrable i ht.1) htarget
  rw [expConv_const _ _ _ _ hν] at hlo
  change _ ≤ G.targetConv i t at hlo
  have hnear := (abs_le.mp (G.activity_near_targetConv i hnoise t ht)).1
  change -(2 * activityNoiseRoom size) ≤ G.x t i - G.targetConv i t at hnear
  dsimp only [activityNoiseRoom] at hnear
  nlinarith [mul_nonneg hm.1.le (sub_nonneg.mpr he1)]

/-- The full joint stop closes for the continuing fixed family. The sensory
premise describes the local pattern code, and the two noise premises concern
actual cumulative innovations. No successful act or relation bound is supplied. -/
theorem fixed_joint_clearance (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ foreground : Finset (Fin (n + 4)),
      1 ≤ foreground.card ∧ foreground.card ≤ 2 ∧ G.input t = sensoryCode n foreground)
    (hxlo : ∀ i, 3 * activityRoom (n + 4) / 2 ≤ G.x 0 i)
    (hxhi : ∀ i, G.x 0 i ≤ 11 / 10) (hr0 : ∀ i, G.r 0 i () ≤ 2)
    (hW0 : ∀ i j, |G.W 0 i j| ≤ preparedRowRadius n)
    (hξx : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom (n + 4))
    (hξW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j,
      |G.driver s.toNNReal (.inl (i, j))| ≤ relationNoiseRoom (n + 4) (preparedRowRadius n)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i, activityRoom (n + 4) < G.x t i ∧ G.x t i < 2) ∧
      (∀ i j, |G.W t i j| < 2 * preparedRowRadius n) := by
  have hsize : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := room_bounds hsize
  have hK := prepared_radius_positive n
  have hden : 0 < 2 - activityRoom (n + 4) := by linarith [hm.2]
  have hxu := activity_upper_without_row G hsize hxhi hξx
  have hru := trace_upper_without_row G hsize hxhi hr0 hξx
  let q : C(HorizonTime 1, Fin (n + 4) ⊕ (Fin (n + 4) × Fin (n + 4)) → ℝ) :=
    ⟨fun t k ↦ match k with
      | .inl i => (2 - G.x t i) / (2 - activityRoom (n + 4))
      | .inr ij => G.W t ij.1 ij.2 / (2 * preparedRowRadius n), by
        apply continuous_pi
        intro k
        cases k <;>
          dsimp [PhysicalGlobalData.x, PhysicalGlobalData.W, mindActivity, mindRelation] <;>
          fun_prop⟩
  have q0 : ‖q ⟨0, by norm_num, by norm_num⟩‖ < 1 := by
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro k
    cases k with
    | inl i =>
      change ‖(2 - G.x 0 i) / (2 - activityRoom (n + 4))‖ < 1
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [hxhi i]) hden)]
      apply (div_lt_one hden).mpr
      linarith [hxlo i, hm.1]
    | inr ij =>
      change ‖G.W 0 ij.1 ij.2 / (2 * preparedRowRadius n)‖ < 1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by norm_num) hK)]
      apply (div_lt_one (mul_pos (by norm_num) hK)).mpr
      linarith [hW0 ij.1 ij.2]
  have qbounds (s : HorizonTime 1) (hs : ‖q s‖ ≤ 1) :
      (∀ i, activityRoom (n + 4) ≤ G.x s i) ∧
      (∀ i j, |G.W s i j| ≤ 2 * preparedRowRadius n) := by
    constructor
    · intro i
      have hi := (norm_le_pi_norm (q s) (.inl i)).trans hs
      change ‖(2 - G.x s i) / (2 - activityRoom (n + 4))‖ ≤ 1 at hi
      rw [Real.norm_eq_abs] at hi
      have hh := (div_le_one hden).mp (abs_le.mp hi).2
      linarith
    · intro i j
      have hi := (norm_le_pi_norm (q s) (.inr (i, j))).trans hs
      change ‖G.W s i j / (2 * preparedRowRadius n)‖ ≤ 1 at hi
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by norm_num) hK)] at hi
      exact (div_le_one (mul_pos (by norm_num) hK)).mp hi
  have qinside : ∀ s : HorizonTime 1, ‖q s‖ < 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨T, _, hT, hpre⟩ := continuousPath_first_exit (by norm_num : (0 : ℝ) ≤ 1) q q0 hn
    have hclosed (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) :
        (∀ i, activityRoom (n + 4) ≤ G.x s i) ∧
        (∀ i j, |G.W s i j| ≤ 2 * preparedRowRadius n) :=
      qbounds ⟨s, hs.1, hs.2.trans T.property.2⟩ (hpre _ hs.2)
    have htargets (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) :
        ∀ i, 2 * activityRoom (n + 4) < G.target i s := by
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans T.property.2⟩
      obtain ⟨fg, hfg1, hfg2, hfg⟩ := hcode s hs1
      exact (actual_fixed_targets n G hdata s fg hfg1 hfg2 hfg
        (fun i ↦ (hxu s hs1 i).le) (hru s hs1) (hclosed s hs).2).1
    have hinput (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (i : Fin (n + 4)) :
        G.input s i ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨fg, _, _, hfg⟩ := hcode s ⟨hs.1, hs.2.trans T.property.2⟩
      rw [hfg]
      exact ⟨(sensory_code_bounds n fg i).1.le, (sensory_code_bounds n fg i).2⟩
    have hrow := fixed_row_envelope n G hdata T.property.1 hinput
      (fun s hs i ↦ ⟨(hclosed s hs).1 i,
        (hxu s ⟨hs.1, hs.2.trans T.property.2⟩ i).le⟩) hW0
      (fun s hs ↦ hξW s ⟨hs.1, hs.2.trans T.property.2⟩) T ⟨T.property.1, le_rfl⟩
    have hxT (i : Fin (n + 4)) : activityRoom (n + 4) < G.x T i :=
      activity_lower_until G hsize T.property i (hxlo i) (hξx i)
        (fun s hs ↦ (htargets s hs i).le)
    have hwT (i j : Fin (n + 4)) : |G.W T i j| < 2 * preparedRowRadius n :=
      (hrow i j).trans_lt ((constructed_row_envelope hsize hK).1 T T.property)
    have hstrict : ‖q T‖ < 1 := by
      apply (pi_norm_lt_iff zero_lt_one).mpr
      intro k
      cases k with
      | inl i =>
        change ‖(2 - G.x T i) / (2 - activityRoom (n + 4))‖ < 1
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [hxu T T.property i]) hden)]
        exact (div_lt_one hden).mpr (by linarith [hxT i])
      | inr ij =>
        change ‖G.W T ij.1 ij.2 / (2 * preparedRowRadius n)‖ < 1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by norm_num) hK)]
        exact (div_lt_one (mul_pos (by norm_num) hK)).mpr (hwT ij.1 ij.2)
    exact (ne_of_lt hstrict) hT
  intro t ht
  have hqt := qinside ⟨t, ht⟩
  constructor
  · intro i
    have hi := (norm_le_pi_norm (q ⟨t, ht⟩) (.inl i)).trans_lt hqt
    change ‖(2 - G.x t i) / (2 - activityRoom (n + 4))‖ < 1 at hi
    rw [Real.norm_eq_abs] at hi
    have hh := (div_lt_one hden).mp (abs_lt.mp hi).2
    exact ⟨by linarith, hxu t ht i⟩
  · intro i j
    have hi := (norm_le_pi_norm (q ⟨t, ht⟩) (.inr (i, j))).trans_lt hqt
    change ‖G.W t i j / (2 * preparedRowRadius n)‖ < 1 at hi
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by norm_num) hK)] at hi
    exact (div_lt_one (mul_pos (by norm_num) hK)).mp hi

/-- Unit-age re-entry follows from the closed joint stop. All incoming rows,
traces, and activities are carried, and the values remain arbitrary and live. -/
theorem fixed_block_reentry (n : ℕ) (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = (fixedParameters n).mind.drift)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ foreground : Finset (Fin (n + 4)),
      1 ≤ foreground.card ∧ foreground.card ≤ 2 ∧ G.input t = sensoryCode n foreground)
    (hxlo : ∀ i, 3 * activityRoom (n + 4) / 2 ≤ G.x 0 i)
    (hxhi : ∀ i, G.x 0 i ≤ 11 / 10) (hr0 : ∀ i, G.r 0 i () ≤ 2)
    (hW0 : ∀ i j, |G.W 0 i j| ≤ preparedRowRadius n)
    (hξx : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom (n + 4))
    (hξW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j,
      |G.driver s.toNNReal (.inl (i, j))| ≤ relationNoiseRoom (n + 4) (preparedRowRadius n)) :
    (∀ i, 3 * activityRoom (n + 4) / 2 ≤ G.x 1 i ∧ G.x 1 i ≤ 11 / 10) ∧
    (∀ i, G.r 1 i () ≤ 2) ∧ (∀ i j, |G.W 1 i j| < preparedRowRadius n) := by
  have hsize : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hclear := fixed_joint_clearance n G hdata hcode hxlo hxhi hr0 hW0 hξx hξW
  have hru := trace_upper_without_row G hsize hxhi hr0 hξx
  have htarget (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ i, 2 * activityRoom (n + 4) ≤ G.target i s := by
    obtain ⟨fg, hl, hu, hfg⟩ := hcode s hs
    have h := actual_fixed_targets n G hdata s fg hl hu hfg
      (fun i ↦ ((hclear s hs).1 i).2.le) (hru s hs)
      (fun i j ↦ ((hclear s hs).2 i j).le)
    exact fun i ↦ (h.1 i).le
  have hν : 20 ≤ G.data.activity.ν := by rw [hdata]; exact le_rfl
  refine ⟨fun i ↦ actual_activity_unit_reentry G i hsize hν (hxlo i) (hxhi i)
    (hξx i) (fun s hs ↦ htarget s hs i), hru 1 ⟨by norm_num, le_rfl⟩, ?_⟩
  have hinput (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin (n + 4)) :
      G.input s i ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨fg, _, _, hfg⟩ := hcode s hs
    rw [hfg]
    exact ⟨(sensory_code_bounds n fg i).1.le, (sensory_code_bounds n fg i).2⟩
  have hrow := fixed_row_envelope n G hdata (by norm_num : (0 : ℝ) ≤ 1) hinput
    (fun s hs i ↦ ⟨((hclear s hs).1 i).1.le, ((hclear s hs).1 i).2.le⟩) hW0 hξW
    1 ⟨by norm_num, le_rfl⟩
  exact fun i j ↦ (hrow i j).trans_lt
    (constructed_row_envelope hsize (prepared_radius_positive n)).2

end
end MindFormal.A595Paper

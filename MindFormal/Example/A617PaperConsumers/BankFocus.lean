import MindFormal.Example.A617PaperConsumers.BankCopy
import MindFormal.Run.NativeWindow

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0)
  (reverse : Bool) (q : Fin 11) (f : Occupants) (hf : OccupantsAllowed f) (ω : Ω)
local notation "W" => world noise B reverse q f hf
local notation "E" => experimentWorld noise hs B hB H (world noise B reverse q f hf)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld noise hs B hB H (world noise B reverse q f hf)) ω

theorem teaching_input_close (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) ready) (i : Fin 32) :
    |(G).input r i - teachingDisplay reverse r i| ≤ ε := by
  rw [input_from_record noise hs B hB H reverse q f hf ω hω r
    ⟨hr.1, hr.2.trans (by norm_num [ready])⟩]
  have hh := world_teaching noise B reverse q f hf hr.2
    (nativeActionHistory ((G).native 25 false)) ω i
  exact abs_le.mpr ⟨(neg_nonpos.mpr ε_pos.le).trans hh.1, hh.2⟩

theorem teaching_target_lower
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j,
      |(G).driver s.toNNReal (.inr (.inl j))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j l,
      |(G).driver s.toNNReal (.inl (j, l))| ≤ noiseBudget)
    (k : Fin 12) {r : ℝ} (hr : r ∈ Ioc (teachingStart k) (teachingEnd k)) :
    (3 / 10 : ℝ) ≤ (G).target (taughtCommand reverse k) r := by
  have hk : (k.val : ℝ) ≤ 11 := by exact_mod_cast (show k.val ≤ 11 by omega)
  have hr0 : 0 ≤ r :=
    (show 0 ≤ teachingStart k by dsimp [teachingStart]; positivity).trans hr.1.le
  have hr24 : r ≤ ready := by norm_num [ready]; dsimp [teachingEnd] at hr; linarith [hr.2]
  have hc := actual_caps noise hs B hB H reverse q f hf ω hω hx hw r
    ⟨hr0, hr24.trans (by norm_num [ready])⟩
  have hh := role_target_bound noise ((G).state r) ((G).input r)
    (teachingDisplay reverse r) ((G).pulse r) ((G).realPath r).property
    hc.1 hc.2.2 ((G).input_nonneg r)
    (fun i ↦ (teaching_display_bounds reverse r i).1)
    (teaching_input_close noise hs B hB H reverse q f hf ω hω ⟨hr0, hr24⟩)
    ((G).pulse_mem r) (taughtCommand reverse k)
  have hdisp : teachingDisplay reverse r = teachingVector reverse k :=
    pulse_value teachingStart teachingEnd (teachingVector reverse)
      teaching_order teaching_disjoint hr
  rw [hdisp, teaching_vector_target] at hh
  simp only [true_or, ↓reduceIte] at hh
  change |normalizedTarget 1 g ((G).J r) (taughtCommand reverse k) -
    (10 / 31 - g)| ≤ roleTargetError 1 relationCap at hh
  rw [target_as_normalized noise hs B hB H W ω]
  have hn : (3 / 10 : ℝ) + roleTargetError 1 relationCap ≤ 10 / 31 - g := by
    norm_num [roleTargetError, roleRawError, relationCap, ε, g]
  linarith only [(abs_le.mp hh).1, hn]

theorem teaching_activity_lower
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j,
      |(G).driver s.toNNReal (.inr (.inl j))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j l,
      |(G).driver s.toNNReal (.inl (j, l))| ≤ noiseBudget)
    (k : Fin 12) {t : ℝ}
    (ht : t ∈ Icc (teachingStart k + 1 / 100) (teachingEnd k)) :
    (1 / 5 : ℝ) < mindActivity ((G).state t) (taughtCommand reverse k) := by
  have ha : 0 ≤ teachingStart k := by dsimp [teachingStart]; positivity
  have hat : teachingStart k ≤ t := by linarith [ht.1]
  have hk : (k.val : ℝ) ≤ 11 := by exact_mod_cast (show k.val ≤ 11 by omega)
  have ht25 : t ≤ 25 := by dsimp [teachingEnd] at ht; linarith [ht.2]
  have hg : 0 ≤ (G).data.activity.g := by
    rw [(physical_constants noise hs B hB H W ω).2.2.1]
    norm_num [g]
  have hn := ((G).activity_from_bounds (taughtCommand reverse k) ha hat
    (lo := 3 / 10) (hi := 1) (b := 2 * noiseBudget)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [noiseBudget])
    (fun r hr ↦ ⟨teaching_target_lower noise hs B hB H reverse q f hf ω hω hx hw k
      ⟨hr.1, hr.2.trans ht.2⟩, ((G).target_bounds _ r).2.le.trans (sub_le_self 1 hg)⟩)
    (fun r hr ↦ driver_increment noise hs B hB H W ω ⟨ha, by linarith⟩
      ⟨ha.trans hr.1, hr.2.trans ht25⟩ hx (taughtCommand reverse k))).1
  rw [(physical_constants noise hs B hB H W ω).1] at hn
  have he : Real.exp (-ν * (t - teachingStart k)) ≤ 1 / (1 + ν / 100) := by
    apply (Real.exp_le_exp.mpr (show - ν * (t - teachingStart k) ≤ -(ν / 100) by
      have hν0 : 0 ≤ ν := by norm_num [ν]
      nlinarith [mul_le_mul_of_nonneg_left ht.1 hν0])).trans
    rw [Real.exp_neg]
    have hh : 1 + ν / 100 ≤ Real.exp (ν / 100) := by
      linarith only [Real.add_one_le_exp (ν / 100)]
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num [ν] : (0 : ℝ) < 1 + ν / 100) hh
  have hprod := mul_nonneg (((G).realPath (teachingStart k)).property.1
    (taughtCommand reverse k)) (Real.exp_pos (-ν * (t - teachingStart k))).le
  change 0 ≤ mindActivity ((G).state (teachingStart k)) (taughtCommand reverse k) *
    Real.exp (-ν * (t - teachingStart k)) at hprod
  have he' := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 3 / 10)
  have hnum : (1 / 5 : ℝ) < 3 / 10 - (3 / 10) * (1 / (1 + ν / 100)) - 4 * noiseBudget := by
    norm_num [ν, noiseBudget]
  change 3 / 10 + (mindActivity ((G).state (teachingStart k)) (taughtCommand reverse k) - 3 / 10) *
    Real.exp (-ν * (t - teachingStart k)) - 2 * (2 * noiseBudget) ≤ _ at hn
  rw [sub_mul] at hn
  have hsub := sub_le_sub hprod he'
  have hsum := add_le_add_right hsub (3 / 10 : ℝ)
  have hlast := sub_le_sub_right hsum (4 * noiseBudget)
  have hleft : (3 / 10 : ℝ) - (3 / 10) * (1 / (1 + ν / 100)) - 4 * noiseBudget ≤
      3 / 10 + (mindActivity ((G).state (teachingStart k)) (taughtCommand reverse k) *
        Real.exp (-ν * (t - teachingStart k)) - (3 / 10) * Real.exp (-ν * (t - teachingStart k))) -
          4 * noiseBudget := by
    simpa only [sub_eq_add_neg, zero_add] using hlast
  have hright : 3 / 10 + (mindActivity ((G).state (teachingStart k)) (taughtCommand reverse k) *
      Real.exp (-ν * (t - teachingStart k)) - (3 / 10) * Real.exp (-ν * (t - teachingStart k))) -
        4 * noiseBudget ≤ mindActivity ((G).state t) (taughtCommand reverse k) := by
    convert hn using 1
    ring
  exact hnum.trans_le (hleft.trans hright)

/-- Each sensed demonstration contains both an actual native IV focus and
an actual native V act. Every earlier release remains in both schedules. -/
theorem teaching_native_events
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j,
      |(G).driver s.toNNReal (.inr (.inl j))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j l,
      |(G).driver s.toNNReal (.inl (j, l))| ≤ noiseBudget)
    (k : Fin 12) (c : Bool) :
    ∃ j t i, t ∈ Icc (teachingStart k + 1 / 100) (teachingStart k + 11 / 100) ∧
      (((G).native 25 c).search j).event = some (t, i) := by
  have ha : 0 ≤ teachingStart k := by dsimp [teachingStart]; positivity
  have hk : (k.val : ℝ) ≤ 11 := by exact_mod_cast (show k.val ≤ 11 by omega)
  have hp : (G).pause c = (1 / 10 : ℝ) := by
    change (mind noise).pause c = _
    cases c <;> norm_num [mind, base, RationalMind.toInstance]
  apply native_event_in_window ((G).native 25 c) (by linarith)
    (by rw [hp]; linarith)
    (by dsimp [teachingStart]; linarith) (taughtCommand reverse k)
  intro t ht
  have hb := teaching_activity_lower noise hs B hB H reverse q f hf ω hω hx hw k
    ⟨ht.1, by dsimp [teachingEnd, teachingStart] at ht ⊢; linarith [ht.2]⟩
  have he := (abs_lt.mp (score_error ε_pos
    (mindActivity ((G).state t) (taughtCommand reverse k),
      mindValue ((G).state t) (taughtCommand reverse k)))).1
  cases c
  · rw [action_guard noise hs B hB H reverse q f hf ω]
    have hc : (taughtCommand reverse k).val < 6 := by
      cases reverse <;> simp [taughtCommand] <;> omega
    rw [ite_eq_left hc]
    change 0 ≤ score ε (mindActivity ((G).state t) (taughtCommand reverse k),
      mindValue ((G).state t) (taughtCommand reverse k)) - 2 / 10 ^ 23
    have hn : (2 / 10 ^ 23 : ℝ) + ε < 1 / 5 := by norm_num [ε]
    linarith only [hb, he, hn]
  · have hα : (G).reads.awarenessBar = (1 / 10 ^ 23 : ℝ) := by
      change (mind noise).reads.awarenessBar = _
      norm_num [mind, base, RationalMind.toInstance]
    have hι : (G).reads.attentionBar = (1 / 10 : ℝ) := by
      change (mind noise).reads.attentionBar = _
      norm_num [mind, base, RationalMind.toInstance]
    change 0 ≤ min (mindActivity ((G).state t) (taughtCommand reverse k) -
      (G).reads.awarenessBar) ((G).reads.attention
        (physicalReadState (taughtCommand reverse k) ((G).realPath t)) - (G).reads.attentionBar)
    rw [hα, hι]
    change 0 ≤ min (mindActivity ((G).state t) (taughtCommand reverse k) - 1 / 10 ^ 23)
      (score ε (mindActivity ((G).state t) (taughtCommand reverse k),
        mindValue ((G).state t) (taughtCommand reverse k)) - 1 / 10)
    have hn : (1 / 10 : ℝ) + ε < 1 / 5 := by norm_num [ε]
    have hαnum : (1 / 10 ^ 23 : ℝ) < 1 / 5 := by norm_num
    exact le_min (by linarith only [hb, hαnum])
      (by linarith only [hb, he, hn])

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank

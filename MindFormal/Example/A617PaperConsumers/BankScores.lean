import MindFormal.Example.A617PaperConsumers.BankEstimates
import MindFormal.Run.A617PaperConsumers.FirstAfterCut

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem command_of_output (reverse : Bool) (i : Fin 32) (hi : i.val < 6) :
    ∃ c : Fin 6, command reverse c = i := by
  cases reverse
  · exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  · refine ⟨⟨5 - i.val, by omega⟩, Fin.ext ?_⟩
    simp only [command, ↓reduceIte]
    omega

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0)
  (reverse : Bool) (q : Fin 11) (f : Occupants) (hf : OccupantsAllowed f) (ω : Ω)
local notation "W" => world noise B reverse q f hf
local notation "E" => experimentWorld noise hs B hB H (world noise B reverse q f hf)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld noise hs B hB H (world noise B reverse q f hf)) ω

theorem score_near_activity (t : ℝ) (i : Fin 32) :
    |(G).reads.output (physicalReadState i ((G).realPath t)) -
      mindActivity ((G).state t) i| < ε :=
  score_error ε_pos _

theorem action_guard (t : ℝ) (i : Fin 32) :
    (G).reads.guards false ((G).realPath t) i =
      if i.val < 6 then (G).reads.output (physicalReadState i ((G).realPath t)) -
        (2 / 10 ^ 23 : ℝ) else - 1 := by
  have hb : (G).reads.actionBar = (2 / 10 ^ 23 : ℝ) := by
    change (mind noise).reads.actionBar = _
    norm_num [mind, base, RationalMind.toInstance]
  change (if decide (i.val < 6) then _ else - 1) = _
  rw [hb]
  simp only [decide_eq_true_eq]



theorem cut_quiet
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
    |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
  (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
    |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) (i : Fin 32) :
    (G).reads.guards false ((G).realPath ready) i < 0 := by
  rw [action_guard noise hs B hB H reverse q f hf ω]
  split_ifs
  · have hb := actual_blank noise hs B hB H reverse q f hf ω hω hx hw i
    have he := (abs_lt.mp (score_near_activity noise hs B hB H reverse q f hf ω ready i)).2
    have hn : (1 / 10 ^ 40 : ℝ) + ε < 2 / 10 ^ 23 := by norm_num [ε]
    linarith only [hb, he, hn]
  · norm_num

theorem wrong_command_score
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
    |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
  (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
    |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) {t : ℝ} (ht : t ∈ Icc (ready : ℝ) 25)
    (hno : ∀ k s i, (((G).native 25 false).search k).event = some (s, i) →
      (ready : ℝ) ≤ s → t ≤ s) (c : Fin 6) (hne : q.val ≠ c.val) :
    (G).reads.output (physicalReadState (command reverse c) ((G).realPath t)) < 2 / 10 ^ 23 := by
  have hb := ((G).activity_from_bounds (command reverse c) ready.coe_nonneg ht.1
    (lo := 0) (hi := 0) (b := 2 * noiseBudget)
    (by norm_num) (by norm_num) le_rfl (by norm_num [noiseBudget]) (by
      intro r hr
      have hh := (actual_command_targets noise hs B hB H reverse q f hf ω hω hx hw
        ⟨hr.1, hr.2.trans ht.2⟩
        (fun k s i he hsr ↦ hr.2.trans (hno k s i he hsr)) c).1 hne
      rw [hh]; exact ⟨le_rfl, le_rfl⟩)
    (fun r hr ↦ driver_increment noise hs B hB H W ω
      (by norm_num [ready]) ⟨ready.coe_nonneg.trans hr.1, hr.2.trans ht.2⟩ hx _)).2
  rw [(physical_constants noise hs B hB H W ω).1] at hb
  simp only [referenceActivity, sub_zero, zero_add] at hb
  have he : Real.exp (-ν * (t - ready)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hn : 0 ≤ ν := by norm_num [ν]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (sub_nonneg.mpr ht.1))
  have hh := actual_blank noise hs B hB H reverse q f hf ω hω hx hw (command reverse c)
  have hprod := mul_le_mul hh.le he (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 40)
  have hs' := (abs_lt.mp (score_near_activity noise hs B hB H reverse q f hf ω t
    (command reverse c))).2
  have hn : (1 / 10 ^ 40 : ℝ) + 4 * noiseBudget + ε < 2 / 10 ^ 23 := by norm_num [noiseBudget, ε]
  simp only [mul_one] at hprod
  have hact : mindActivity ((G).state t) (command reverse c) ≤
      (1 / 10 ^ 40 : ℝ) + 4 * noiseBudget := hb.trans (by
    convert add_le_add_left hprod (4 * noiseBudget) using 1
    ring)
  calc
    _ < mindActivity ((G).state t) (command reverse c) + ε := by
      simpa only [add_comm] using (sub_lt_iff_lt_add.mp hs')
    _ ≤ ((1 / 10 ^ 40 : ℝ) + 4 * noiseBudget) + ε := add_le_add_left hact ε
    _ < _ := hn

theorem correct_command_score
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
    |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
  (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
    |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) (c : Fin 6) (hqc : q.val = c.val)
    (hno : ∀ k s i, (((G).native 25 false).search k).event = some (s, i) →
      (ready : ℝ) ≤ s → (ready : ℝ) + 1 / 5 ≤ s) :
    (2 / 10 ^ 23 : ℝ) < (G).reads.output
      (physicalReadState (command reverse c) ((G).realPath ((ready : ℝ) + 1 / 5))) := by
  have ha : 0 ≤ (ready : ℝ) + 1 / 100 := by positivity
  have hb := ((G).activity_from_bounds (command reverse c) ha
    (by linarith : (ready : ℝ) + 1 / 100 ≤ (ready : ℝ) + 1 / 5)
    (lo := 4 / 10 ^ 23) (hi := 1) (b := 2 * noiseBudget)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [noiseBudget]) (by
      intro r hr
      have hrt : r ∈ Ioc (ready : ℝ) 25 :=
        ⟨by linarith [hr.1], by norm_num [ready] at hr ⊢; linarith [hr.2]⟩
      have hh := (actual_command_targets noise hs B hB H reverse q f hf ω hω hx hw hrt
        (fun k s i he hsr ↦ hr.2.trans (hno k s i he hsr)) c).2 hqc (by linarith [hr.1])
      have hu := ((G).target_bounds (command reverse c) r).2.le
      rw [(physical_constants noise hs B hB H W ω).2.2.1] at hu
      exact ⟨hh, hu.trans (sub_le_self 1 (by norm_num [g]))⟩)
    (fun r hr ↦ driver_increment noise hs B hB H W ω
      (by norm_num [ready]) ⟨ha.trans hr.1, by norm_num [ready] at hr ⊢; linarith [hr.2]⟩
        hx _)).1
  rw [(physical_constants noise hs B hB H W ω).1] at hb
  have he : Real.exp (-ν * ((ready : ℝ) + 1 / 5 - ((ready : ℝ) + 1 / 100))) ≤ 1 / 10 := by
    rw [show - ν * ((ready : ℝ) + 1 / 5 - ((ready : ℝ) + 1 / 100)) = -(ν * (19 / 100)) by ring,
      Real.exp_neg]
    have hh : 1 + ν * (19 / 100) ≤ Real.exp (ν * (19 / 100)) := by
      linarith only [Real.add_one_le_exp (ν * (19 / 100))]
    exact (show (Real.exp (ν * (19 / 100)))⁻¹ ≤ 1 / (1 + ν * (19 / 100)) by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num [ν]) hh).trans
        (by norm_num [ν])
  have hp := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 4 / 10 ^ 23)
  have hz := ((G).realPath ((ready : ℝ) + 1 / 100)).property.1 (command reverse c)
  have hxp := mul_nonneg hz (Real.exp_pos
    (-ν * ((ready : ℝ) + 1 / 5 - ((ready : ℝ) + 1 / 100)))).le
  change 0 ≤ mindActivity ((G).state ((ready : ℝ) + 1 / 100)) (command reverse c) *
    Real.exp (-ν * ((ready : ℝ) + 1 / 5 - ((ready : ℝ) + 1 / 100))) at hxp
  have hs' := (abs_lt.mp (score_near_activity noise hs B hB H reverse q f hf ω
    ((ready : ℝ) + 1 / 5) (command reverse c))).1
  dsimp only [referenceActivity] at hb
  rw [sub_mul] at hb
  have hn : (2 / 10 ^ 23 : ℝ) + ε + 4 * noiseBudget < 4 / 10 ^ 23 - (4 / 10 ^ 23) * (1 / 10) := by
    norm_num [noiseBudget, ε]
  linarith only [hb, hp, hxp, hs', hn]

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank

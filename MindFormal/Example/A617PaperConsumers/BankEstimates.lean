import MindFormal.Example.A617PaperConsumers.BankRouting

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



theorem actual_caps
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
    |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
  (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
    |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) : ∀ t ∈ Icc (0 : ℝ) 25,
    (∀ i, mindActivity ((G).state t) i ≤ 1) ∧
    (∀ i, mindTrace ((G).state t) i () ≤ 1) ∧
    (∀ i j, |mindRelation ((G).state t) i j| ≤ relationCap) := by
  intro t ht
  have hh := global_caps noise hs B hB H W ω
    (actual_input_bound noise hs B hB H reverse q f hf ω hω) hx hw t ht
  exact ⟨hh.1, hh.2.1, fun i j ↦ (hh.2.2 i j).le⟩

theorem actual_blank
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
    |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
  (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
    |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) :
    ∀ i, mindActivity ((G).state ready) i < 1 / 10 ^ 40 := by
  have hc := actual_caps noise hs B hB H reverse q f hf ω hω hx hw
  apply blank_ready noise hs B hB H W ω (hc 23 (by norm_num)).1 _ hx
    (fun t ht ↦ (hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2)
  intro t ht i
  rw [input_from_record noise hs B hB H reverse q f hf ω hω t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hready : t ≤ ready := by norm_num [ready]; exact ht.2
  have hzero := teaching_zero_after reverse ht.1
  simp only [received, hready, not_lt.mpr hready, ↓reduceIte, false_and, add_zero,
    hzero, Pi.zero_apply, zero_add]
  split_ifs
  · exact (feedback_bounds _ _).2
  · exact ε_pos.le

theorem actual_query_enclosure
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
    |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
  (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
    |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) {t : ℝ} (ht : t ∈ Icc (ready : ℝ) 25)
    (hno : ∀ k s i, (((G).native 25 false).search k).event = some (s, i) →
      (ready : ℝ) ≤ s → t ≤ s) :
    (∀ i, mindActivity ((G).state t) i ≤ queryActivity q i + sensoryError) ∧
    ((ready : ℝ) + 1 / 100 ≤ t → ∀ i,
      |mindActivity ((G).state t) i - queryActivity q i| ≤ sensoryError) ∧
    (∀ c j, |mindRelation ((G).state t) (command reverse c) j -
      firstOrderMatrix reverse (command reverse c) j| ≤ acquisitionError) := by
  have hc := actual_caps noise hs B hB H reverse q f hf ω hω hx hw
  have hreturn s (hrs : s ∈ Ioc (ready : ℝ) t) i :
      |(G).input s i - queryVector q i| ≤ ε :=
    actual_query_input noise hs B hB H reverse q f hf ω hω
      ⟨hrs.1, hrs.2.trans ht.2⟩ (fun k u j he hu ↦ hrs.2.trans (hno k u j he hu)) i
  have ha := query_activity_close noise hs B hB H W ω q ht.1 ht.2
    (fun i ↦ (actual_blank noise hs B hB H reverse q f hf ω hω hx hw i).le)
    (fun s hrs ↦ hc s ⟨ready.coe_nonneg.trans hrs.1, hrs.2.trans ht.2⟩) hreturn hx
  refine ⟨ha.1, ha.2, ?_⟩
  intro c j
  apply (query_prefix_matrix noise hs B hB H W ω reverse q
    (by norm_num [ready] at ht; linarith [ht.1]) ht.2 _
    (fun s hrs ↦ hx s ⟨hrs.1, hrs.2.trans ht.2⟩)
    (fun s hrs ↦ hw s ⟨hrs.1, hrs.2.trans ht.2⟩)
    (fun s hrs ↦ (hc s ⟨hrs.1, hrs.2.trans ht.2⟩).2.2) c j).le
  exact Filter.Eventually.of_forall fun s hrs i ↦ by
    rw [query_input_formula]
    by_cases hsready : s ≤ ready
    · rw [ite_eq_left hsready]
      rw [input_from_record noise hs B hB H reverse q f hf ω hω s
        ⟨hrs.1, hrs.2.trans ht.2⟩]
      have hb := world_teaching noise B reverse q f hf hsready
        (nativeActionHistory ((G).native 25 false)) ω i
      change 0 ≤ received reverse q f (s, actionPast s
        (nativeActionHistory ((G).native 25 false))) i - teachingDisplay reverse s i ∧
        received reverse q f (s, actionPast s
          (nativeActionHistory ((G).native 25 false))) i - teachingDisplay reverse s i ≤ ε at hb
      exact abs_le.mpr ⟨(neg_nonpos.mpr ε_pos.le).trans hb.1, hb.2⟩
    · rw [ite_eq_right hsready]
      exact hreturn s ⟨lt_of_not_ge hsready, hrs.2⟩ i

theorem actual_command_targets
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
    |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
  (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
    |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) {t : ℝ} (ht : t ∈ Ioc (ready : ℝ) 25)
    (hno : ∀ k s i, (((G).native 25 false).search k).event = some (s, i) →
      (ready : ℝ) ≤ s → t ≤ s) (c : Fin 6) :
    (q.val ≠ c.val → (G).target (command reverse c) t = 0) ∧
    (q.val = c.val → (ready : ℝ) + 1 / 100 ≤ t →
      (4 / 10 ^ 23 : ℝ) ≤ (G).target (command reverse c) t) := by
  have hc := actual_caps noise hs B hB H reverse q f hf ω hω hx hw t
    ⟨ready.coe_nonneg.trans ht.1.le, ht.2⟩
  have he := actual_query_enclosure noise hs B hB H reverse q f hf ω
    hω hx hw ⟨ht.1.le, ht.2⟩ hno
  have hret := actual_query_input noise hs B hB H reverse q f hf ω hω ht hno
  have hpool := query_pool_close noise hs B hB H W ω q t hc.1 hc.2.2 hret
  have hpred := command_prediction_upper reverse q c ((G).state t)
    ((G).realPath t).property hc.1 he.1 (he.2.2 c)
  have hdrive := drive_bounds ε_pos.le ((G).input_nonneg t (command reverse c))
    ((G).pulse_mem t (command reverse c)) (mindValue ((G).state t) (command reverse c))
  have hu : (G).input t (command reverse c) ≤ ε := by
    have hh := (abs_le.mp (hret (command reverse c))).2
    simpa only [query_command_input_zero, sub_zero] using hh
  have hraw : (G).J t (command reverse c) ≤ queryCharge reverse q c +
      predictionTolerance + 3 * ε := by
    rw [raw_formula noise hs B hB H W ω]
    apply max_le
    · linarith only [hpred, hdrive.2, hu]
    · have hh := query_charge_nonneg reverse q c
      have hp : 0 ≤ predictionTolerance := by norm_num [predictionTolerance]
      have hε := ε_pos.le
      positivity
  have hm := command_target_margins reverse q c ((G).J t)
    (fun i ↦ (G).data.transform.nonneg _) hpool hraw
  rw [target_as_normalized noise hs B hB H W ω]
  refine ⟨hm.1, fun hq hdelay ↦ hm.2 hq ?_⟩
  have hp := (abs_le.mp (command_prediction_close reverse q c ((G).state t)
    ((G).realPath t).property hc.1 (he.2.1 hdelay) (he.2.2 c))).1
  rw [raw_formula noise hs B hB H W ω]
  apply le_trans _ (le_max_left _ _)
  have hS : queryCharge reverse q c - predictionTolerance ≤
      (∑ j, mindRelation ((G).state t) (command reverse c) j *
        mindActivity ((G).state t) j) := by linarith only [hp]
  exact hS.trans (le_add_of_nonneg_left
    (((G).input_nonneg t (command reverse c)).trans hdrive.1))

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank

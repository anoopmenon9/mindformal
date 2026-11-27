import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayEvent
import MindFormal.Example.RetellingSeparation.Symmetric.PromptChoice
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def triggers : Finset Contents := {cue,source,promptOne,promptTwo}

theorem mem_triggers (i : Contents) : i ∈ triggers ↔ trigger i := by
  simp [triggers,trigger]

theorem pool_pair_lower (J : Contents → ℝ) (h0 : ∀ i, 0 ≤ J i)
    (i j : Contents) (hij : i ≠ j) : 1+J i+J j ≤ pool 1 J := by
  have hj : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
  have he := Finset.sum_erase_add Finset.univ J (Finset.mem_univ i)
  have hh := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ.erase i) ↦ h0 k) hj
  unfold pool
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "J" => transformed s hs G hG use sourceQuery high ω

theorem postdelay_nonmotor_off
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : background i) (hm : ¬ratingMotor i)
    (hc : i ≠ calendarChoice sourceQuery t) : J t i = 0 := by
  have ht0 : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have hw := (background_cue_prefix s hs G hG use sourceQuery high ω hω hb ht0 hq t
    ⟨ht0.1,le_rfl⟩ i hi).le
  have hp := background_prediction_envelope s hs G hG use sourceQuery high ω hb t ht0 i hw
  rw [initial_inactive_nonmotor ((ℛ).x t) i hi hm] at hp
  have hx := (activity_cap s hs G hG use sourceQuery high ω hb t ht0 cue).2
  have hq0 : (ℛ).pulse t i = 0 := by rw [hq t ⟨ht0.1,le_rfl⟩ i,ite_eq_right hi.1]
  have hd : drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) ≤ 1/100000 := by
    by_cases hip : i = primary
    · subst i
      have hu := (ongoing_input s hs G hG use sourceQuery high ω hω t ht0).2
      have hl : level high ≤ 2 := by cases high <;> norm_num [level]
      have htime : t ≤ 301 := ht.2
      have hb' := (drive_bounds (q := (ℛ).pulse t primary) ((ℛ).input_nonneg t primary) (by rw
        [hq0])
        (mindValue ((ℛ).state t) primary)).2
      rw [hu,hq0] at hb'
      rw [hu,hq0]
      linarith
    · rw [actual_off_choice_input s hs G hG use sourceQuery high ω hω t ht.1 i hi.1 hip hc,hq0]
      simp [drive]
  have hn : 10^5*epsilon < (1/100000 : ℝ) := by norm_num [epsilon]
  unfold transformed
  rw [inputs_read]
  apply max_eq_right
  unfold actualRaw
  linarith

theorem postdelay_choice_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    J t (calendarChoice sourceQuery t) ≤ 1001/100 := by
  let i := calendarChoice sourceQuery t
  have hi := trigger_background (calendarChoice_trigger sourceQuery t)
  have ht0 : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have hw := (background_cue_prefix s hs G hG use sourceQuery high ω hω hb ht0 hq t
    ⟨ht0.1,le_rfl⟩ i hi.1).le
  have hp := background_prediction_envelope s hs G hG use sourceQuery high ω hb t ht0 i hw
  rw [initial_inactive_nonmotor ((ℛ).x t) i hi.1 hi.2.1] at hp
  have hx := (activity_cap s hs G hG use sourceQuery high ω hb t ht0 cue).2
  have hq0 : (ℛ).pulse t i = 0 := by rw [hq t ⟨ht0.1,le_rfl⟩ i,ite_eq_right hi.1.1]
  have hu := actual_choice_input_upper s hs G hG use sourceQuery high ω hω t ht.1
  have hd := (drive_bounds (q := (ℛ).pulse t i) ((ℛ).input_nonneg t i) (by rw [hq0]) (mindValue
    ((ℛ).state t) i)).2
  rw [hq0] at hd
  have hn : 10^5*epsilon < (1/100000 : ℝ) := by norm_num [epsilon]
  change max (actualRaw s hs G hG use sourceQuery high ω t i) 0 ≤ 1001/100
  apply max_le _ (by norm_num)
  unfold actualRaw
  rw [hq0]
  dsimp only [i] at *
  linarith

theorem postdelay_event_lower
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    21+(209/10)*(ℛ).x t cue ≤ J t event := by
  have ht0 : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have he := (event_drive_at_focus s hs G hG use sourceQuery high ω hω hb t ht0
    (hq t ⟨ht0.1,le_rfl⟩)).1
  have hw := event_cue_after_delay s hs G hG use sourceQuery high ω hω hb ht hq
  have hQ := rowRemainder_lower s hs G hG use sourceQuery high ω hb t ht0 event
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht0
  have hp := mul_le_mul_of_nonneg_right hw.le (hx cue).1
  have hp' : 0 ≤ (ℛ).W t event cue*epsilon*((ℛ).x t original+(ℛ).x t replacement) := by
    positivity [hw,epsilon_pos,(hx original).1,(hx replacement).1]
  have hn : 20*epsilon+100*innovationAllowance < (1/1000 : ℝ) := by
    norm_num [epsilon,innovationAllowance]
  have hraw : 21+(209/10)*(ℛ).x t cue ≤ actualRaw s hs G hG use sourceQuery high ω t event := by
    unfold actualRaw
    rw [prediction_reduction]
    change 21+(209/10)*(ℛ).x t cue ≤ (ℛ).data.drive ((ℛ).input t event) ((ℛ).pulse t event)
      (mindValue ((ℛ).state t) event)-1+((ℛ).W t event cue*((ℛ).x t cue+
        epsilon*((ℛ).x t original+(ℛ).x t replacement))+rowRemainder s hs G hG use sourceQuery
          high ω t event)
    nlinarith
  exact hraw.trans (le_max_left _ _)

theorem postdelay_trigger_targets
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    (∑ i ∈ triggers,(ℛ).target i t) ≤ 63/200 := by
  let q := calendarChoice sourceQuery t
  have hqbg := trigger_background (calendarChoice_trigger sourceQuery t)
  have hqmem : q ∈ triggers := (mem_triggers q).mpr (calendarChoice_trigger sourceQuery t)
  have hJ0 : ∀ i,0 ≤ J t i := fun i ↦ le_max_right _ _
  have hpair := pool_pair_lower (J t) hJ0 event q (Ne.symm hqbg.1.1)
  have hpos := pool_pos 1 (J t) (by norm_num) hJ0
  have hE := postdelay_event_lower s hs G hG use sourceQuery high ω hω hb ht hq
  have hx : 0 ≤ (ℛ).x t cue := ((ℛ).realPath t).property.1 cue
  have hJe : 21 ≤ J t event := by linarith
  have hJq := postdelay_choice_upper s hs G hG use sourceQuery high ω hω hb ht hq
  have hqT : (ℛ).target q t ≤ 63/200 := by
    rw [target_read]
    apply max_le _ (by norm_num)
    have hh : J t q/pool 1 (J t) ≤ 63/200 := by
      apply (div_le_iff₀ hpos).mpr
      dsimp only [q] at *
      linarith
    linarith
  have hz : ∀ i ∈ triggers,i ≠ q → (ℛ).target i t = 0 := by
    intro i hi hne
    have hh := trigger_background ((mem_triggers i).mp hi)
    have hJ := postdelay_nonmotor_off s hs G hG use sourceQuery high ω hω hb ht hq i hh.1 hh.2.1 hne
    rw [target_read]
    simp [normalizedTarget,hJ]
  simpa only [Finset.sum_eq_single q (fun i hi hn ↦ hz i hi hn)
    (fun hn ↦ (hn hqmem).elim)] using hqT

end
end MindFormal.RetellingSeparation.Symmetric

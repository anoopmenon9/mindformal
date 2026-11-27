import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayTargets
import MindFormal.Example.RetellingSeparation.Symmetric.NativeReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

lemma initial_other_activity {i : Contents} (hi : i ≠ event) : initialActivity i ≤ 1/5 := by
  simp only [initialActivity,ite_eq_right hi]
  split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem complete_focus_prefix_activities
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    12/25-4*innovationAllowance ≤ (ℛ).x t event ∧
      ∀ i,i ≠ event → (ℛ).x t i ≤ 63/200+4*innovationAllowance := by
  have hT (u : ℝ) (hui : u ∈ Icc (0 : ℝ) t) :
      12/25 ≤ (ℛ).target event u ∧ ∀ i,i ≠ event → (ℛ).target i u ≤ 63/200 := by
    have hqu : ∀ v ∈ Icc (0 : ℝ) u,∀ i,(ℛ).pulse v i = if i = event then 1 else 0 :=
      fun v hv i ↦ hq v ⟨hv.1,hv.2.trans hui.2⟩ i
    by_cases hD : u < delay
    · constructor
      · linarith [delay_event_target s hs G hG use sourceQuery high ω hω hb hui.1 hD hqu u
          ⟨hui.1,le_rfl⟩]
      · intro i hi
        by_cases hd : i = original ∨ i = replacement
        · linarith [delay_detail_target_upper s hs G hG use sourceQuery high ω hω hb hui.1 hD hqu u
            ⟨hui.1,le_rfl⟩ i hd]
        · rw [delay_background_zero_target s hs G hG use sourceQuery high ω hω hb hui.1 hD hqu u
            ⟨hui.1,le_rfl⟩ i ⟨hi,not_or.mp hd⟩]
          norm_num
    · have huH : u ∈ Icc delay horizon := ⟨not_lt.mp hD,hui.2.trans ht.2⟩
      exact ⟨postdelay_event_target s hs G hG use sourceQuery high ω hω hb hu huH hqu,
        fun i hi ↦ postdelay_other_target_upper s hs G hG use sourceQuery high ω hω hb hu huH hqu
          i hi⟩
  have hnoise (i : Contents) (u : ℝ) (hui : u ∈ Icc (0 : ℝ) t) :
      |(ℛ).driver u.toNNReal (.inr (.inl i))-(ℛ).driver 0 (.inr (.inl i))| ≤ 2*innovationAllowance
        :=
    (abs_sub _ _).trans (by
      have h1 := hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hui.2.trans ht.2)) (.inr (.inl i))
      have h0 := hb 0 (by norm_num [horizon]) (.inr (.inl i))
      linarith)
  constructor
  · have he := (ℛ).activity_from_bounds event (a := 0) le_rfl ht.1 (lo := 12/25) (hi := 1)
      (b := 2*innovationAllowance) (by norm_num) (by norm_num) (by norm_num)
      (by positivity [allowance_pos]) (fun u hui ↦ ⟨(hT u ⟨hui.1.le,hui.2⟩).1,
        by linarith [((ℛ).target_bounds event u).2,(ℛ).data.activity.g_pos]⟩) (by
          simpa only [Real.toNNReal_zero] using hnoise event)
    rw [experiment_initial] at he
    change referenceActivity (ℛ).data.activity.ν (12/25) (3/4) (t-0)-2*(2*innovationAllowance) ≤
      (ℛ).x t event ∧ _ at he
    simp only [referenceActivity,sub_zero] at he
    nlinarith [he.1,Real.exp_pos (-(ℛ).data.activity.ν*t)]
  · intro i hi
    have he := (ℛ).activity_from_bounds i (a := 0) le_rfl ht.1 (lo := 0) (hi := 63/200)
      (b := 2*innovationAllowance) (by norm_num) (by norm_num) (by norm_num)
      (by positivity [allowance_pos]) (fun u hui ↦ ⟨((ℛ).target_bounds i u).1,
        (hT u ⟨hui.1.le,hui.2⟩).2 i hi⟩) (by simpa only [Real.toNNReal_zero] using hnoise i)
    rw [experiment_initial] at he
    change _ ∧ (ℛ).x t i ≤ referenceActivity (ℛ).data.activity.ν (63/200) (initialActivity i) (t-0)+
      2*(2*innovationAllowance) at he
    have hp := mul_nonpos_of_nonpos_of_nonneg
      (show initialActivity i-63/200 ≤ 0 by linarith [initial_other_activity hi])
      (Real.exp_pos (-(ℛ).data.activity.ν*t)).le
    simp only [referenceActivity,sub_zero] at he
    linarith [he.2]

/-- Every IV release through the complete original-noise horizon. Continuous
state bounds reach the next release from its strict, previously selected prefix. -/
theorem complete_focus_releases
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) :
    ∀ m : ℕ,(m : ℝ)*(ℛ).pause true ≤ horizon →
      (((ℛ).native horizon true).search m).event = some ((m : ℝ)*(ℛ).pause true,event) := by
  let S := (ℛ).native horizon true
  have hpa := focus_pause s hs G hG use sourceQuery high ω
  apply native_schedule_strict S (fun _ ↦ event)
  intro m hm hp
  by_cases hm0 : m = 0
  · subst m
    simp only [Nat.cast_zero,zero_mul]
    have hz : (ℛ).realPath 0 = preparation := by
      apply Subtype.ext
      exact experiment_initial s hs G hG use sourceQuery high preparation ω
    rw [hz]
    exact ⟨prepared_focus_qualifies s,fun i hi _ ↦ prepared_focus_wins s i hi⟩
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hmH : (m : ℝ) ≤ horizon := by simpa only [hpa,mul_one] using hm
    have hq : ∀ t ∈ Ico (0 : ℝ) (m : ℝ),∀ i,(ℛ).pulse t i = if i = event then 1 else 0 := by
      intro t ht i
      rw [physicalGlobal_native_focus_field (ℛ) horizon t ⟨ht.1,ht.2.le.trans hmH⟩]
      have hh := native_schedule_held_pulse S event hp ht.1 (by simpa only [hpa,mul_one] using ht.2)
      rw [show (ℛ).native horizon true = S from rfl,hh]
      simp [heldMode,eq_comm]
    have he : 23/50-4*innovationAllowance ≤ (ℛ).x (m : ℝ) event := by
      have hc : Continuous (fun t ↦ -(ℛ).x t event) := by
        unfold PhysicalGlobalData.x mindActivity
        fun_prop
      have hh := closed_prefix_le hc hmpos (b := -(23/50-4*innovationAllowance)) (by
        intro t ht
        have hx := (complete_focus_prefix_activities s hs G hG use sourceQuery high ω hω hb hu
          ⟨ht.1,ht.2.le.trans hmH⟩ (fun u hui i ↦ hq u ⟨hui.1,hui.2.trans_lt ht.2⟩ i)).1
        linarith)
      have hz := hh (m : ℝ) ⟨hmpos.le,le_rfl⟩
      linarith
    have ho : ∀ i,i ≠ event → (ℛ).x (m : ℝ) i ≤ 8/25+8*innovationAllowance := by
      intro i hi
      have hc : Continuous (fun t ↦ (ℛ).x t i) := by
        unfold PhysicalGlobalData.x mindActivity
        fun_prop
      apply closed_prefix_le hc hmpos (fun t ht ↦ ?_) (m : ℝ) ⟨hmpos.le,le_rfl⟩
      have hx := (complete_focus_prefix_activities s hs G hG use sourceQuery high ω hω hb hu
        ⟨ht.1,ht.2.le.trans hmH⟩ (fun u hui i ↦ hq u ⟨hui.1,hui.2.trans_lt ht.2⟩ i)).2 i hi
      linarith [allowance_pos]
    have hmargin := focused_event_margin s hs G hG use sourceQuery high ω hω hb
      (m : ℝ) ⟨hmpos.le,hmH⟩ he ho
    simpa only [hpa,mul_one] using
      (show 0 ≤ (ℛ).reads.guards true ((ℛ).realPath (m : ℝ)) event ∧
        ∀ i,i ≠ event → 0 ≤ (ℛ).reads.guards true ((ℛ).realPath (m : ℝ)) i →
          (ℛ).reads.scores true ((ℛ).realPath (m : ℝ)) i <
            (ℛ).reads.scores true ((ℛ).realPath (m : ℝ)) event from
        ⟨by linarith [hmargin.1],fun i hi _ ↦ by linarith [hmargin.2 i hi]⟩)

theorem complete_native_focus
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) :
    ∀ t ∈ Icc (0 : ℝ) horizon,∀ i,(ℛ).pulse t i = if i = event then 1 else 0 := by
  have hpa := focus_pause s hs G hG use sourceQuery high ω
  intro t ht i
  rw [physicalGlobal_native_focus_field (ℛ) horizon t ht]
  have hh := native_schedule_held_pulse ((ℛ).native horizon true) event (m := 302) (by
    intro k hk
    apply complete_focus_releases s hs G hG use sourceQuery high ω hω hb hu
    rw [hpa,mul_one]
    have hk301 : (k : ℝ) ≤ 301 := by exact_mod_cast (show k ≤ 301 by omega)
    exact hk301) ht.1 (by
      rw [hpa]
      norm_num only [Nat.cast_ofNat,mul_one]
      exact ht.2.trans_lt (by norm_num [horizon]))
  rw [hh]
  simp [heldMode,eq_comm]

end
end MindFormal.RetellingSeparation.Symmetric

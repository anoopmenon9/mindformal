import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayActivities
import MindFormal.Tools.RetellingSeparation.PrefixClosure
import MindFormal.Run.NativeHeldFocus
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem focus_pause : (ℛ).pause true = 1 := by
  change ((1 : ℚ) : ℝ)=1
  norm_num

theorem focus_score (t : ℝ) (i : Contents) :
    (ℛ).reads.scores true ((ℛ).realPath t) i = (ℛ).x t i + (ℛ).v t i 0 ()/100 := by
  change (mind s).reads.attention (physicalReadState i ((ℛ).realPath t)) = _
  exact attention_read s _ i

theorem focus_guard (t : ℝ) (i : Contents) :
    (ℛ).reads.guards true ((ℛ).realPath t) i =
      min ((ℛ).x t i-1/10) ((ℛ).x t i+(ℛ).v t i 0 ()/100-2/5) := by
  change min _ ((mind s).reads.attention (physicalReadState i ((ℛ).realPath t)) - _) = _
  rw [attention_read]
  change min ((ℛ).x t i-((1/10 : ℚ) : ℝ))
    ((ℛ).x t i+(ℛ).v t i 0 ()/100-((2/5 : ℚ) : ℝ)) = _
  norm_num

theorem delay_focus_margin
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay)
    (he : 3 / 4 - 4 * innovationAllowance ≤ (ℛ).x t event)
    (ho : ∀ i, i ≠ event → (ℛ).x t i ≤ 1 / 5 + 8 * innovationAllowance) :
    0 ≤ (ℛ).reads.guards true ((ℛ).realPath t) event ∧
      ∀ i, i ≠ event → (ℛ).reads.scores true ((ℛ).realPath t) i <
        (ℛ).reads.scores true ((ℛ).realPath t) event := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨ht.1,ht.2.trans (by norm_num [delay,questionLength,epsilon,horizon])⟩
  have hv := abs_lt.mp (all_values_bound s hs G hG use sourceQuery high ω hω hb t htH event)
  have hbnum : innovationAllowance < (1/1000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  constructor
  · rw [focus_guard]
    exact le_min (by linarith) (by linarith)
  · intro i hi
    rw [focus_score,focus_score]
    have hv' := abs_lt.mp (all_values_bound s hs G hG use sourceQuery high ω hω hb t htH i)
    have hx := ho i hi
    linarith

/-- Every delay release is selected by the actual IV search. Earlier
selections supply only the strict prefix pulse; continuity carries its
derived state bounds to the next release. -/
theorem delay_native_releases
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    ∀ m : ℕ, (m : ℝ)*(ℛ).pause true ≤ delay →
      (((ℛ).native delay true).search m).event=some ((m : ℝ)*(ℛ).pause true,event) := by
  let S := (ℛ).native delay true
  have hpa : (ℛ).pause true = 1 := focus_pause s hs G hG use sourceQuery high ω
  change ∀ m : ℕ, (m : ℝ)*(ℛ).pause true ≤ delay →
    (S.search m).event=some ((m : ℝ)*(ℛ).pause true,event)
  apply native_schedule_strict S (fun _ ↦ event)
  intro m hm hp
  by_cases hm0 : m=0
  · subst m
    simp only [Nat.cast_zero,zero_mul]
    have hz : (ℛ).realPath 0=preparation := by
      apply Subtype.ext
      exact experiment_initial s hs G hG use sourceQuery high preparation ω
    rw [hz]
    exact ⟨prepared_focus_qualifies s,fun i hi _ ↦ prepared_focus_wins s i hi⟩
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hm100 : m < 100 := by
      have hD100 : delay < (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
      rw [hpa,mul_one] at hm
      exact_mod_cast hm.trans_lt hD100
    have hmD : (m : ℝ) < delay := by
      have hm99 : (m : ℝ) ≤ 99 := by exact_mod_cast (show m ≤ 99 by omega)
      exact hm99.trans_lt delay_gt
    have hq : ∀ t ∈ Ico (0 : ℝ) (m : ℝ), ∀ i,
        (ℛ).pulse t i=if i=event then 1 else 0 := by
      intro t ht i
      rw [physicalGlobal_native_focus_field (ℛ) delay t ⟨ht.1,ht.2.le.trans hmD.le⟩]
      have hheld := native_schedule_held_pulse S event hp ht.1
        (by simpa only [hpa,mul_one] using ht.2)
      rw [show (ℛ).native delay true=S from rfl,hheld]
      simp [heldMode,eq_comm]
    have he : 3/4-4*innovationAllowance ≤ (ℛ).x (m : ℝ) event := by
      have hc : Continuous (fun t ↦ -(ℛ).x t event) := by
        unfold PhysicalGlobalData.x mindActivity
        fun_prop
      have hc' := closed_prefix_le hc hmpos (b:=-(3/4-4*innovationAllowance)) (by
        intro t ht
        have hb' := delay_event_activity s hs G hG use sourceQuery high ω hω hb ht.1
          (ht.2.trans hmD) (fun u hu i ↦ hq u ⟨hu.1,hu.2.trans_lt ht.2⟩ i) t ⟨ht.1,le_rfl⟩
        linarith)
      have hh := hc' (m : ℝ) ⟨hmpos.le,le_rfl⟩
      linarith
    have ho : ∀ i, i ≠ event → (ℛ).x (m : ℝ) i ≤ 1/5+8*innovationAllowance := by
      intro i hi
      have hc : Continuous (fun t ↦ (ℛ).x t i) := by
        unfold PhysicalGlobalData.x mindActivity
        fun_prop
      apply closed_prefix_le hc hmpos (fun t ht ↦
        delay_other_activity s hs G hG use sourceQuery high ω hω hb ht.1
          (ht.2.trans hmD) (fun u hu j ↦ hq u ⟨hu.1,hu.2.trans_lt ht.2⟩ j)
          t ⟨ht.1,le_rfl⟩ i hi) (m : ℝ) ⟨hmpos.le,le_rfl⟩
    have hmargin := delay_focus_margin s hs G hG use sourceQuery high ω hω hb
      (m : ℝ) ⟨hmpos.le,hmD.le⟩ he ho
    simpa only [hpa,mul_one] using
      (show 0 ≤ (ℛ).reads.guards true ((ℛ).realPath (m : ℝ)) event ∧
        ∀ i, i ≠ event → 0 ≤ (ℛ).reads.guards true ((ℛ).realPath (m : ℝ)) i →
          (ℛ).reads.scores true ((ℛ).realPath (m : ℝ)) i <
            (ℛ).reads.scores true ((ℛ).realPath (m : ℝ)) event from
        ⟨hmargin.1,fun i hi _ ↦ hmargin.2 i hi⟩)

theorem delay_native_focus
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    ∀ t ∈ Icc (0 : ℝ) delay, ∀ i, (ℛ).pulse t i = if i=event then 1 else 0 := by
  let S := (ℛ).native delay true
  have hpa : (ℛ).pause true = 1 := focus_pause s hs G hG use sourceQuery high ω
  have hsel := delay_native_releases s hs G hG use sourceQuery high ω hω hb
  intro t ht i
  rw [physicalGlobal_native_focus_field (ℛ) delay t ht]
  have hh := native_schedule_held_pulse S event (m:=100) (by
    intro k hk
    apply hsel
    rw [hpa,mul_one]
    have hk99 : (k : ℝ) ≤ 99 := by exact_mod_cast (show k ≤ 99 by omega)
    exact hk99.trans delay_gt.le) ht.1
      (by rw [hpa]; norm_num only [Nat.cast_ofNat,mul_one]
          exact ht.2.trans_lt (by norm_num [delay,questionLength,epsilon]))
  rw [show (ℛ).native delay true=S from rfl,hh]
  simp [heldMode,eq_comm]

end
end MindFormal.RetellingSeparation.Symmetric

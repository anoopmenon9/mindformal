import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayInputs
import MindFormal.Example.RetellingSeparation.Symmetric.DelayPool
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem ordinaryInput_pair (use : Use) (t : ℝ) :
    (ordinaryInput use t original=0 ∧ ordinaryInput use t replacement=0) ∨
    (ordinaryInput use t original=5 ∧ ordinaryInput use t replacement=0) ∨
    (ordinaryInput use t original=0 ∧ ordinaryInput use t replacement=5) := by
  by_cases h : t<1 <;> cases use <;> simp [ordinaryInput,h,original,replacement]

theorem ordinaryInput_values (use : Use) (t : ℝ) (i : Contents) :
    ordinaryInput use t i=0 ∨ ordinaryInput use t i=5 := by
  by_cases h : t<1 <;> by_cases hd : i=original <;> by_cases hb : i=replacement <;>
    cases use <;> simp [ordinaryInput,h,hd,hb] <;> tauto

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "J" => transformed s hs G hG use sourceQuery high ω

theorem transformed_nonnegative (t : ℝ) (i : Contents) : 0 ≤ J t i := by
  rw [transformed,inputs_read]
  exact le_max_right _ _

theorem target_read (t : ℝ) (i : Contents) :
    (ℛ).target i t=normalizedTarget 1 (1/1000) (J t) i := by
  change normalizedTarget ((1:ℚ):ℝ) ((1/1000:ℚ):ℝ) (J t) i=_
  norm_num

theorem delay_detail_sum
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    J t original+J t replacement ≤ 4+errorBudget := by
  have hu (i : Contents) (hi : i=original ∨ i=replacement) (h : ordinaryInput use t i=0) :=
    delay_unused_J s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hi h
  have hv (i : Contents) (hi : i=original ∨ i=replacement) (h : ordinaryInput use t i=5) :=
    delay_used_J s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hi h
  rcases ordinaryInput_pair use t with ⟨hd,hb'⟩ | ⟨hd,hb'⟩ | ⟨hd,hb'⟩
  · rw [hu original (Or.inl rfl) hd,hu replacement (Or.inr rfl) hb']
    have hE : 0 < errorBudget := by norm_num [errorBudget,epsilon]
    linarith
  · rw [hu replacement (Or.inr rfl) hb',add_zero]
    linarith [(abs_lt.mp (hv original (Or.inl rfl) hd)).2]
  · rw [hu original (Or.inl rfl) hd,zero_add]
    linarith [(abs_lt.mp (hv replacement (Or.inr rfl) hb')).2]

theorem delay_event_target
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : 4/5 ≤ (ℛ).target event t := by
  rw [target_read]
  exact (delay_pool (J t) (transformed_nonnegative s hs G hG use sourceQuery high ω t)
    (delay_background_J s hs G hG use sourceQuery high ω hω hb hH hD hq t ht)
    (delay_event_J s hs G hG use sourceQuery high ω hω hb hH hD hq t ht)
    (delay_detail_sum s hs G hG use sourceQuery high ω hω hb hH hD hq t ht)).2.2

theorem delay_used_target_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents)
    (hi : i = original ∨ i = replacement) (hu : ordinaryInput use t i = 5) :
    3/20 ≤ (ℛ).target i t ∧ (ℛ).target i t ≤ 4/25 := by
  rw [target_read]
  exact delay_used_target (J t) (transformed_nonnegative s hs G hG use sourceQuery high ω t)
    (delay_background_J s hs G hG use sourceQuery high ω hω hb hH hD hq t ht)
    (delay_event_J s hs G hG use sourceQuery high ω hω hb hH hD hq t ht)
    (delay_detail_sum s hs G hG use sourceQuery high ω hω hb hH hD hq t ht) i hi
    (delay_used_J s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hi hu)

theorem delay_detail_target_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents)
    (hi : i = original ∨ i = replacement) : (ℛ).target i t ≤ 4/25 := by
  rcases ordinaryInput_values use t i with hu | hu
  · rw [target_read,normalizedTarget,
      delay_unused_J s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hi hu]
    norm_num
  · exact (delay_used_target_bounds s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hi hu).2

end
end MindFormal.RetellingSeparation.Symmetric

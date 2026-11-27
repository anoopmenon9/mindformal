import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.OuterRelations
import MindFormal.Example.RetellingSeparation.Symmetric.ValueBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem preparedPresence_bounds (i : Contents) :
    0 ≤ preparedPresence i ∧ preparedPresence i ≤ 1 := by
  unfold preparedPresence
  split_ifs <;> norm_num [epsilon]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem complete_prediction_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    |∑ k, (ℛ).W t i k*(ℛ).x t k| ≤ 303000 := by
  calc
    _ ≤ ∑ k, |(ℛ).W t i k*(ℛ).x t k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Contents, (20000:ℝ)*(101/100) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (activity_cap s hs G hG use sourceQuery high ω hb t ht k).1]
      exact mul_le_mul (all_relations_bound s hs G hG use sourceQuery high ω hb t ht i k).le
        (activity_cap s hs G hG use sourceQuery high ω hb t ht k).2.le
        (activity_cap s hs G hG use sourceQuery high ω hb t ht k).1 (by norm_num)
    _ = _ := by norm_num

theorem full_error_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    |actualError (ℛ) i t| ≤ 303024 := by
  have hp := complete_prediction_bound s hs G hG use sourceQuery high ω hb t ht i
  have he := actual_drive_bound s hs G hG use sourceQuery high ω t i
  unfold actualError
  exact (abs_sub _ _).trans (by
    change |(ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i)|+
      |∑ k, (ℛ).W t i k*(ℛ).x t k| ≤ _
    rw [abs_of_nonneg he.1]
    linarith)

theorem relation_drift_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i j : Contents) :
    |assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) (.inl (i,j))| < 10^6 := by
  rw [full_writer s hs G hG use sourceQuery high ω hb t ht]
  have hp := preparedPresence_bounds j
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht i
  have hw := all_relations_bound s hs G hG use sourceQuery high ω hb t ht i j
  have he := full_error_bound s hs G hG use sourceQuery high ω hb t ht i
  have hm := actual_gain_bounds s hs G hG use sourceQuery high ω t
  have hA : |(1/2)*preparedPresence j*actualError (ℛ) i t| ≤ (1/2)*303024 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      abs_of_nonneg hp.1]
    nlinarith [mul_le_mul hp.2 he (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  have hB : |(1/2)*(ℛ).x t i*(preparedPresence j-(ℛ).W t i j)| ≤
      (1/2)*(101/100)*20001 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),abs_of_nonneg hx.1]
    have hdiff : |preparedPresence j-(ℛ).W t i j| ≤ 20001 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hp.1]; linarith)
    exact mul_le_mul (by linarith : (1/2)*(ℛ).x t i ≤ (1/2)*(101/100))
      hdiff (abs_nonneg _) (by norm_num)
  have hsum := (abs_add_le _ _).trans (add_le_add hA hB)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ actualGain (ℛ) t)]
  have hmul := mul_le_mul hm.2.le hsum (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  norm_num at hmul ⊢
  linarith

theorem residual_abs_bound
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    |residual s hs G hG use sourceQuery high ω t| < 12 := by
  have hp := residual_positive s hs G hG use sourceQuery high ω hω hb t ht
  have hc := abs_lt.mp (cue_value_bound s hs G hG use sourceQuery high ω hω hb t ht)
  have hd := abs_lt.mp (receiver_value_bound s hs G hG use sourceQuery high ω hω hb t ht original
    (Or.inl rfl))
  have hbb := abs_lt.mp (receiver_value_bound s hs G hG use sourceQuery high ω hω hb t ht
    replacement (Or.inr rfl))
  have hD := mul_lt_mul_of_pos_left hd.1 epsilon_pos
  have hB := mul_lt_mul_of_pos_left hbb.1 epsilon_pos
  have hl : level high ≤ 2 := by cases high <;> norm_num [level]
  have ht' : t ≤ 301 := ht.2
  have hsmall : 2*epsilon*(6*epsilon+innovationAllowance) < (1/100:ℝ) := by
    norm_num [epsilon,innovationAllowance]
  rw [abs_of_pos (by linarith : 0 < residual s hs G hG use sourceQuery high ω t)]
  unfold residual
  linarith

theorem scalar_value_drift_bound
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    |assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t)
      (.inr (.inr (.inl (i,0,()))))| < 12 := by
  rw [value_drift s hs G hG use sourceQuery high ω hω hb t ht,abs_mul,
    abs_of_nonneg (preparedPresence_bounds i).1]
  have hmul := mul_le_mul_of_nonneg_right (preparedPresence_bounds i).2
    (abs_nonneg (residual s hs G hG use sourceQuery high ω t))
  rw [one_mul] at hmul
  exact hmul.trans_lt (residual_abs_bound s hs G hG use sourceQuery high ω hω hb t ht)

theorem relation_increment_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon) (i j : Contents) :
    |(ℛ).W t i j-(ℛ).W a i j| ≤ 10^6*(t-a)+2*innovationAllowance := by
  have hinc := (ℛ).coord_bound_from (.inl (i,j)) rfl ha hat
    (fun u hu ↦ (relation_drift_bound s hs G hG use sourceQuery high ω hb u
      ⟨ha.trans hu.1.le,hu.2.le.trans ht⟩ i j).le)
  have hnoise : |(ℛ).driver t.toNNReal (.inl (i,j))-(ℛ).driver a.toNNReal (.inl (i,j))| ≤
      2*innovationAllowance := (abs_sub _ _).trans (by
    linarith [hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht) (.inl (i,j)),
      hb a.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hat.trans ht)) (.inl (i,j))])
  exact hinc.trans (add_le_add le_rfl hnoise)

theorem value_increment_bound
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon) (i : Contents) :
    |(ℛ).v t i 0 ()-(ℛ).v a i 0 ()| ≤ 12*(t-a)+2*innovationAllowance := by
  have hinc := (ℛ).coord_bound_from (.inr (.inr (.inl (i,0,())))) rfl ha hat
    (fun u hu ↦ (scalar_value_drift_bound s hs G hG use sourceQuery high ω hω hb u
      ⟨ha.trans hu.1.le,hu.2.le.trans ht⟩ i).le)
  have hnoise : |(ℛ).driver t.toNNReal (.inr (.inr (.inl (i,0,()))))-
      (ℛ).driver a.toNNReal (.inr (.inr (.inl (i,0,()))))| ≤ 2*innovationAllowance :=
    (abs_sub _ _).trans (by
      linarith [hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht) (.inr (.inr (.inl (i,0,())))),
        hb a.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hat.trans ht)) (.inr (.inr (.inl
          (i,0,()))))])
  exact hinc.trans (add_le_add le_rfl hnoise)

theorem short_phase_relation_bill
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (hshort : t - a ≤ questionLength) (i j : Contents) :
    |(ℛ).W t i j-(ℛ).W a i j| ≤ 10^8*epsilon+2*innovationAllowance := by
  have he := relation_increment_bound s hs G hG use sourceQuery high ω hb ha hat ht i j
  unfold questionLength at hshort
  nlinarith

end
end MindFormal.RetellingSeparation.Symmetric

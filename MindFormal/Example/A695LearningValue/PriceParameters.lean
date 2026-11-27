import MindFormal.Example.A695LearningValue.PricePulseNative

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set
open scoped NNReal

structure ReadBudget (information : Bool) where
  C : ℝ
  H : ℝ
  α : ℝ
  v : ℝ
  d : ℝ
  b : ℝ
  s : ℚ
  C_positive : 0 < C
  C_small : C ≤ 1
  H_positive : 0 < H
  H_small : H ≤ 1
  α_positive : 0 < α
  v_positive : 0 < v
  v_small : v ≤ 1
  d_positive : 0 < d
  b_positive : 0 < b
  s_positive : 0 < s
  s_small : (s : ℝ) ≤ 1
  entering_value : d ≤ v/2
  pulse_small : pulseError information s d b < 1
  read_box : 2*(pulseError information s d b+v+2*b+readM information*H) < C
  rivals : pulseError information s d b+4*b < α
  arrival : α ≤ (1/4000)*(1-Real.exp (-H))-4*b
  bar_small : α < ((1/4000)*(1-Real.exp (-H)))/2
  margin : ∀ priced view z, ‖z-queryCenter information priced view‖ < C → ∀ i : Fin 3,
    if winner information priced view=some i then
      1/4000 < target information (queryInput information priced view) z (concept i)
    else target information (queryInput information priced view) z (concept i)=0

/-- The full-state bounds are fixed before choosing the positive slow
learning rate. Thus there is no hidden rate-dependent Gronwall choice. -/
theorem read_budget_of_margin (information : Bool) (C : ℝ) (hC : 0 < C) (hC1 : C ≤ 1)
    (hmargin : ∀ priced view z, ‖z - queryCenter information priced view‖ < C → ∀ i : Fin 3,
      if winner information priced view=some i then
        1/4000 < target information (queryInput information priced view) z (concept i)
      else target information (queryInput information priced view) z (concept i)=0) :
    ∃ P : ReadBudget information, P.C=C := by
  let H := min 1 (C/(128*(readM information+1)))
  have hM := readM_nonnegative information
  have hpM := pulseM_nonnegative information
  have hT := pulseLength_positive
  have hHp : 0 < H := by dsimp [H]; positivity
  have hH1 : H ≤ 1 := min_le_left _ _
  have hMH : readM information*H < C/128 := by
    have hb := min_le_right 1 (C/(128*(readM information+1)))
    change H ≤ C/(128*(readM information+1)) at hb
    have hp : 0 < 128*(readM information+1) := by positivity
    have hh := (le_div_iff₀ hp).mp hb
    nlinarith
  let α := ((1/4000)*(1-Real.exp (-H)))/8
  have hexp : Real.exp (-H) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hα : 0 < α := by dsimp [α]; positivity
  let e := min (C/128) (α/128)
  have he : 0 < e := by dsimp [e]; positivity
  have heC : e ≤ C/128 := min_le_left _ _
  have heα : e ≤ α/128 := min_le_right _ _
  let A := Real.exp (2*pulseK information*pulseLength)
  have hA : 0 < A := Real.exp_pos _
  have hA1 : 1 ≤ A := Real.one_le_exp (by positivity)
  let d := e/(16*A)
  have hd : 0 < d := by dsimp [d]; positivity
  have hde : d ≤ e/16 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<16)).mpr
    nlinarith
  let c := min 1 (e/(16*A*(pulseM information*pulseLength+1)))
  have hcp : 0 < c := by dsimp [c]; positivity
  obtain ⟨s,hs,hsmax⟩ := exists_rat_btwn hcp
  have hsQ : (0:ℚ) < s := Rat.cast_pos.mp hs
  have hs1 : (s:ℝ) ≤ 1 := hsmax.le.trans (min_le_left _ _)
  have hsb : (s:ℝ)*pulseM information*pulseLength < e/(16*A) := by
    have hh := hsmax.trans_le (min_le_right 1 _)
    have hp : 0 < 16*A*(pulseM information*pulseLength+1) := by positivity
    have hr := (lt_div_iff₀ hp).mp hh
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [pulseM_nonnegative information,pulseLength_positive]
  have hE : pulseError information s d d < e := by
    have hda : d*(16*A)=e := div_mul_cancel₀ _ (by positivity)
    unfold pulseError
    change 2*(d+d+s*pulseM information*pulseLength)*A < e
    have hsba := mul_lt_mul_of_pos_right hsb hA
    have hdA : d*A=e/16 := by nlinarith [hda]
    nlinarith
  refine ⟨{
    C := C, H := H, α := α, v := e, d := d, b := d, s := s
    C_positive := hC, C_small := hC1, H_positive := hHp, H_small := hH1
    α_positive := hα, v_positive := he, v_small := by linarith
    d_positive := hd, b_positive := hd, s_positive := hsQ, s_small := hs1
    entering_value := by linarith
    pulse_small := by linarith
    read_box := by nlinarith
    rivals := by linarith
    arrival := by dsimp only [α] at *; linarith
    bar_small := by dsimp only [α]; linarith
    margin := hmargin },rfl⟩

theorem read_budget_exists (information : Bool) : Nonempty (ReadBudget information) := by
  obtain ⟨C,hC,hC1,hmargin⟩ := uniform_query_margin information
  obtain ⟨P,_⟩ := read_budget_of_margin information C hC hC1 hmargin
  exact ⟨P⟩

/-- A smaller preassigned complete perturbation budget may be reserved
before choosing any read duration, bar, noise or learning rate. -/
theorem read_budget_at_most (information : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ReadBudget information, P.C ≤ δ := by
  obtain ⟨C,hC,hC1,hmargin⟩ := uniform_query_margin information
  obtain ⟨P,hPC⟩ := read_budget_of_margin information (min C δ) (lt_min hC hδ)
    ((min_le_left _ _).trans hC1)
    (fun priced view z hz ↦ hmargin priced view z (hz.trans_le (min_le_left _ _)))
  exact ⟨P,hPC.le.trans (min_le_right _ _)⟩

end
end MindFormal.A695LearningValue.Price

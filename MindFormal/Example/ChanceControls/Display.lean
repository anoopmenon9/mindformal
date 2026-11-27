import MindFormal.Example.ChanceControls.Primitives
import MindFormal.Tools.ChanceControls.Protocol
set_option linter.style.header false

/-! Pictures, prizes and optional numeral signals. The contrast code
uses the observed gap and its direction. It never encodes a chosen answer.
A withheld response prompt keeps the same complete pool while the directed
contrast settles. Both display positions have the identical fixed route. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set Protocol
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def command (i : Fin 2) : Content := i.castAdd 6
def contrastContent (swapped : Bool) : Content := if swapped then 2 else 3
def oppositeContrast (swapped : Bool) : Content := if swapped then 3 else 2

def support (p : Plan) (j : Trial) (active : Bool) (i : Content) : ℝ :=
  if hi : i.val < 2 then
    if active then 1/5 + prize (gamble p j ⟨i.val,hi⟩)/100 else 0
  else if i = contrastContent (side p j) then (6/5)*gap (pair p j)
  else if i = 4 then
    if active then 0 else 2/5 + (prize (high (pair p j)) + prize (low (pair p j)))/100
  else 0

def stageWindow (j : Trial) : Set ℝ := Ioc (prepStart j) (queryStart j+1)
def displayed (p : Plan) (t : ℝ) (i : Content) : ℝ :=
  ∑ j : Trial, if t ∈ stageWindow j then support p j (decide (queryStart j < t)) i else 0
def numeralSignal (p : Plan) (t : ℝ) : ℝ :=
  ∑ j : Trial, if t ∈ stageWindow j then
    chance (high (pair p j)) + 2*chance (low (pair p j)) else 0
def presentation (z : Preparation) (p : Plan) (t : ℝ) (i : Content) : ℝ :=
  displayed p t i + if labels z ∧ i=7 then small*numeralSignal p t else 0

theorem prize_bounds (i : Fin 5) : 4 ≤ prize i ∧ prize i ≤ 5 := by
  fin_cases i <;> norm_num [prize]

theorem chance_bounds (i : Fin 5) : 0 < chance i ∧ chance i < 1 := by
  fin_cases i <;> norm_num [chance]

theorem support_bounds (p : Plan) (j : Trial) (b : Bool) (i : Content) :
    0 ≤ support p j b i ∧ support p j b i ≤ 1/2 := by
  have hh := prize_bounds (high (pair p j))
  have hl := prize_bounds (low (pair p j))
  have hg := (table_bounds (pair p j)).1
  have hg' := (table_bounds (pair p j)).2.1
  unfold support
  split_ifs with hi hb hc hd he
  all_goals
    try have hm := prize_bounds (gamble p j ⟨i.val,hi⟩)
    constructor <;> linarith

theorem stage_disjoint {j k : Trial} {t : ℝ}
    (hj : t ∈ stageWindow j) (hk : t ∈ stageWindow k) : j=k := by
  by_contra hne
  have hn : j.val ≠ k.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · have hr : (j.val : ℝ)+1 ≤ k.val := by exact_mod_cast h
    have hsn : (session j).val ≤ (session k).val := Nat.div_le_div_right h.le
    have hs : ((session j).val : ℝ) ≤ (session k).val := by exact_mod_cast hsn
    dsimp [stageWindow, prepStart, queryStart, washStart] at hj hk
    linarith [hj.2, hk.1]
  · have hr : (k.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
    have hsn : (session k).val ≤ (session j).val := Nat.div_le_div_right h.le
    have hs : ((session k).val : ℝ) ≤ (session j).val := by exact_mod_cast hsn
    dsimp [stageWindow, prepStart, queryStart, washStart] at hj hk
    linarith [hk.2, hj.1]

theorem displayed_at (p : Plan) {j : Trial} {t : ℝ} (ht : t ∈ stageWindow j) :
    displayed p t = support p j (decide (queryStart j < t)) := by
  funext i
  unfold displayed
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left ht
  · intro k _ hkj
    exact ite_eq_right (fun hk ↦ hkj (stage_disjoint hk ht))
  · simp

theorem displayed_off (p : Plan) {t : ℝ} (ht : ∀ j, t ∉ stageWindow j) :
    displayed p t = 0 := by
  funext i
  simp [displayed, ht]

theorem displayed_bounds (p : Plan) (t : ℝ) (i : Content) :
    0 ≤ displayed p t i ∧ displayed p t i ≤ 1/2 := by
  by_cases h : ∃ j, t ∈ stageWindow j
  · obtain ⟨j,hj⟩ := h
    rw [displayed_at p hj]
    exact support_bounds p j _ i
  · rw [displayed_off p (by simpa only [not_exists] using h)]
    norm_num

theorem numeral_bounds (p : Plan) (t : ℝ) :
    0 ≤ numeralSignal p t ∧ numeralSignal p t ≤ 3 := by
  by_cases h : ∃ j, t ∈ stageWindow j
  · obtain ⟨j,hj⟩ := h
    unfold numeralSignal
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
      have hh := chance_bounds (high (pair p j))
      have hl := chance_bounds (low (pair p j))
      constructor <;> linarith
    · intro k _ hkj
      exact ite_eq_right (fun hk ↦ hkj (stage_disjoint hk hj))
    · simp
  · simp [numeralSignal, show ∀ j, t ∉ stageWindow j from by simpa using h]

theorem presentation_error (z : Preparation) (p : Plan) (t : ℝ) (i : Content) :
    |presentation z p t i - displayed p t i| ≤ 3*small := by
  have hn := numeral_bounds p t
  dsimp only [presentation]
  split_ifs <;> simp only [add_sub_cancel_left]
  · rw [abs_mul, abs_of_nonneg small_pos.le, abs_of_nonneg hn.1]
    nlinarith [small_pos]
  · simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) small_pos.le)

theorem presentation_bounds (z : Preparation) (p : Plan) (t : ℝ) (i : Content) :
    0 ≤ presentation z p t i ∧ presentation z p t i ≤ 3/4 := by
  have hd := displayed_bounds p t i
  have hn := numeral_bounds p t
  unfold presentation
  split_ifs
  · constructor
    · exact add_nonneg hd.1 (mul_nonneg small_pos.le hn.1)
    · have he := small_lt
      nlinarith
  · simpa only [add_zero] using ⟨hd.1, hd.2.trans (by norm_num)⟩

theorem displayed_measurable (p : Plan) : Measurable (displayed p) := by
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_sum
  intro j _
  have hm : Measurable (fun t : ℝ ↦ support p j (decide (queryStart j < t)) i) := by
    have h : Measurable (fun t : ℝ ↦ if queryStart j < t then
        support p j true i else support p j false i) :=
      Measurable.ite (measurableSet_Ioi : MeasurableSet (Ioi (queryStart j)))
      (measurable_const : Measurable (fun _ : ℝ ↦ support p j true i))
      (measurable_const : Measurable (fun _ : ℝ ↦ support p j false i))
    convert h using 1
    ext t
    by_cases ht : queryStart j < t <;> simp [ht]
  exact hm.ite measurableSet_Ioc measurable_const

theorem numeral_measurable (p : Plan) : Measurable (numeralSignal p) := by
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.ite measurableSet_Ioc measurable_const

theorem presentation_measurable (z : Preparation) (p : Plan) :
    Measurable (presentation z p) := by
  apply Measurable.of_eval
  intro i
  have hd : Measurable (fun t : ℝ ↦ displayed p t i) :=
    (measurable_pi_apply i).comp (displayed_measurable p)
  by_cases h : labels z ∧ i=7
  · have hm : Measurable (fun t : ℝ ↦ displayed p t i + small*numeralSignal p t) :=
      measurable_add.comp (hd.prodMk ((numeral_measurable p).const_mul small))
    simpa only [presentation, ite_eq_left h] using hm
  · simpa only [presentation, ite_eq_right h, add_zero] using hd

end
end MindFormal.ChanceControls.Native

import MindFormal.Example.ReceiptTiming.CommonPreparation
import MindFormal.Run.NativeWindow

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

theorem exp_neg_plateau {t : ℝ} (ht : 2 ≤ t) : Real.exp (-t) < 21/100 := by
  have hq := exp_four_fifths_bounds
  have he : Real.exp (-8/5:ℝ)=Real.exp (-4/5:ℝ)^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hh : Real.exp (-t) ≤ Real.exp (-8/5:ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [he] at hh
  nlinarith [Real.exp_pos (-4/5:ℝ),sq_nonneg (Real.exp (-4/5:ℝ)-44932897/100000000)]

theorem Preparation.blocks_at_least_ten (P : Preparation) :
    10 ≤ P.Hb ∧ 10 ≤ P.Hw ∧ 10 ≤ P.Ha := by
  have hb : (1:ℝ) ≤ P.nb := by exact_mod_cast P.nb_pos
  have hw : (1:ℝ) ≤ P.nw := by exact_mod_cast P.nw_pos
  have ha : (1:ℝ) ≤ P.na := by exact_mod_cast P.na_pos
  unfold Preparation.Hb Preparation.Hw Preparation.Ha
  constructor
  · linarith
  constructor <;> linarith

theorem preparation_b_plateau (P : Preparation) (v : ℝ → Fin 2 → ℝ)
    {t : ℝ} (ht : t ∈ Icc (2:ℝ) 3) :
    79/250 < mindActivity (preparationState P.Hb P.Hw v t) b ∧
      ∀ j : Content,j≠b → mindActivity (preparationState P.Hb P.Hw v t) j ≤ 21/250 := by
  have hp := P.blocks_at_least_ten
  have htB : t ≤ P.Hb := by linarith [ht.2]
  have htW : t ≤ P.Hb+P.Hw := by linarith [ht.2]
  simp only [preparationState,join,ite_eq_left htW,ite_eq_left htB]
  constructor
  · change 79/250 < trainingX t
    unfold trainingX
    linarith [exp_neg_plateau ht.1]
  · intro j hj
    change (if j=b then trainingX t else 0) ≤ 21/250
    rw [ite_eq_right hj]
    norm_num

theorem preparation_a_plateau (P : Preparation) (v : ℝ → Fin 2 → ℝ)
    {t : ℝ} (ht : t ∈ Icc (P.Hb+P.Hw+2) (P.Hb+P.Hw+3)) :
    79/250 < mindActivity (preparationState P.Hb P.Hw v t) a ∧
      ∀ j : Content,j≠a → mindActivity (preparationState P.Hb P.Hw v t) j ≤ 21/250 := by
  have hp := P.blocks_at_least_ten
  have hn : ¬t ≤ P.Hb+P.Hw := by linarith [ht.1]
  simp only [preparationState,join,ite_eq_right hn]
  constructor
  · change 79/250 < trainingX (t-(P.Hb+P.Hw))
    unfold trainingX
    linarith [exp_neg_plateau (by linarith [ht.1] : 2 ≤ t-(P.Hb+P.Hw))]
  · intro j hj
    change (if j=a then trainingX (t-(P.Hb+P.Hw)) else
      if j=b then residualX (trainingX P.Hb) (P.Hw+(t-(P.Hb+P.Hw))) else 0) ≤ 21/250
    rw [ite_eq_right hj]
    split_ifs
    · have hx := trainingX_bounds (by linarith : 0 ≤ P.Hb)
      have he := exp_neg_plateau
        (by linarith [ht.1] : 2 ≤ P.Hw+(t-(P.Hb+P.Hw)))
      unfold residualX
      nlinarith [Real.exp_pos (-(P.Hw+(t-(P.Hb+P.Hw))))]
    · norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

theorem NativeArmTube.focus_in_plateau {F : ReceiptFamily} {arm : Arm}
    {G : EquationGround Ω Source} {hG : CompletedEquationGround G} {ω : Ω}
    (T : NativeArmTube F arm G hG ω) (w : Content) {L U : ℝ}
    (hL : 0 ≤ L) (hspan : L+1 ≤ U) (hU : U ≤ F.A.P.S)
    (hactivity : ∀ t ∈ Icc L U,
      79/250 < mindActivity (preparationState F.A.P.Hb F.A.P.Hw F.A.v t) w ∧
      ∀ j,j≠w → mindActivity (preparationState F.A.P.Hb F.A.P.Hw F.A.v t) j ≤ 21/250) :
    ∃ k t,t ∈ Icc L U ∧
      ((((F.E arm G hG).supportHistory ω).native F.A.P.H true).search k).event=some (t,w) := by
  let D := (F.E arm G hG).supportHistory ω
  let S := D.native F.A.P.H true
  have hguard (t : ℝ) (ht : t ∈ Icc L U) :
      0 ≤ D.reads.guards true (D.realPath t) w ∧
        ∀ j,j≠w → D.reads.guards true (D.realPath t) j < 0 := by
    have hclose := T.preparation t ⟨hL.trans ht.1,ht.2.trans hU⟩
    have hc (j : Content) := abs_le.mp (coordinate_error (D.state t)
      (preparationState F.A.P.Hb F.A.P.Hw F.A.v t) (.inr (.inl j)))
    have hg (j : Content) : D.reads.guards true (D.realPath t) j=
      min (mindActivity (D.state t) j-1/5) (mindActivity (D.state t) j-3/10) :=
      focus_guard F.ε (D.realPath t) j
    have he := F.e_small
    constructor
    · rw [hg,le_min_iff]
      have hh := (hactivity t ht).1
      have hw := (hc w).1
      change -‖D.state t-preparationState F.A.P.Hb F.A.P.Hw F.A.v t‖ ≤
        mindActivity (D.state t) w-mindActivity (preparationState F.A.P.Hb F.A.P.Hw F.A.v t) w
        at hw
      constructor <;> linarith
    · intro j hj
      rw [hg]
      apply lt_of_le_of_lt (min_le_right _ _) _
      have hh := (hactivity t ht).2 j hj
      have hw := hc j
      change _ ≤ _ ∧ mindActivity (D.state t) j-
        mindActivity (preparationState F.A.P.Hb F.A.P.Hw F.A.v t) j ≤ _ at hw
      linarith [hw.2]
  have hspan' : L + D.pause true ≤ U := by
    change L + ((1 : ℚ) : ℝ) ≤ U
    simpa only [Rat.cast_one] using hspan
  obtain ⟨k,t,i,ht,he⟩ := native_event_in_window S hL hspan'
    (hU.trans (by unfold Preparation.H; linarith)) w (fun t ht ↦ (hguard t ht).1)
  have hq := (S.search k).attained t i he |>.2.2
  have hi : i=w := by
    by_contra hn
    exact (not_lt_of_ge hq) ((hguard t ht).2 i hn)
  exact ⟨k,t,ht,by simpa only [hi] using he⟩

/-- Both cue plateaux contain actual IV events of their cued contents.
The complete native focus history was retained in the joint tube. -/
theorem NativeArmTube.preparation_focus {F : ReceiptFamily} {arm : Arm}
    {G : EquationGround Ω Source} {hG : CompletedEquationGround G} {ω : Ω}
    (T : NativeArmTube F arm G hG ω) :
    (∃ k t,t ∈ Icc (2:ℝ) 3 ∧
      ((((F.E arm G hG).supportHistory ω).native F.A.P.H true).search k).event=some (t,b)) ∧
    (∃ k t,t ∈ Icc (F.A.P.Hb+F.A.P.Hw+2) (F.A.P.Hb+F.A.P.Hw+3) ∧
      ((((F.E arm G hG).supportHistory ω).native F.A.P.H true).search k).event=some (t,a)) := by
  have hp := F.A.P.blocks_at_least_ten
  constructor
  · exact T.focus_in_plateau b (by norm_num) (by norm_num)
      (by unfold Preparation.S; linarith) (fun _ ht ↦ preparation_b_plateau _ _ ht)
  · exact T.focus_in_plateau a (by linarith) (by linarith)
      (by unfold Preparation.S; linarith) (fun _ ht ↦ preparation_a_plateau _ _ ht)

end
end MindFormal.ReceiptTiming

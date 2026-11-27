import MindFormal.Example.A595Carried.ExactRecallInstance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ExactRecall
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The complete moving RC9.8 reference, before proving agreement with its
own native reference and the shared causal returned stream. -/
def reference (high : Bool) : LearningReference (Active.mind 1 0).drift horizon :=
  fullReference _ Active.regular (fun l ↦ by rw [Active.rate_eq]; norm_num)
    horizon (initial high) (fun _ ↦ after) (fun _ ↦ focus)
    measurable_const measurable_const (U:=2) (by norm_num)
    (fun _ _ ↦ by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
      intro i; fin_cases i <;> norm_num [after,Active.before])
    (fun _ _ i ↦ by fin_cases i <;> norm_num [after,Active.before])
    (fun _ _ i ↦ by fin_cases i <;> norm_num [focus,Active.focus])

def referencePath (high : Bool) : ℝ → State :=
  (reference high).path.IccExtend horizon.coe_nonneg

theorem reference_initial (high : Bool) : referencePath high 0=(initial high).val := by
  change (reference high).path.IccExtend horizon.coe_nonneg 0=(initial high).val
  rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem horizon.coe_nonneg _
    (show (0:ℝ)∈Icc 0 (horizon:ℝ) from ⟨le_rfl,horizon.coe_nonneg⟩)]
  exact learningReference_initial (reference high)

theorem initial_ball_box (high : Bool) (s : State) (hs : PhysicalMindState s)
    (h : ‖s-(initial high).val‖≤1/100) : s∈Active.box := by
  have hc (c : Coord) : |s c-(initial high).val c|≤1/100 :=
    (norm_le_pi_norm (s-(initial high).val) c).trans h
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    refine ⟨hs.1 i,?_⟩
    have hi := (abs_le.mp (hc (.inr (.inl i)))).2
    change s (.inr (.inl i))≤1
    fin_cases i <;> norm_num [initial,Recall.preparation,Recall.initial] at hi ⊢ <;> linarith
  · intro i
    refine ⟨hs.2 i (),?_⟩
    have hi := abs_le.mp (hc (.inr (.inr (.inr (i,())))))
    change s (.inr (.inr (.inr (i,()))))≤1
    fin_cases i <;> norm_num [initial,Recall.preparation,Recall.initial] at hi ⊢ <;>
      linarith [hi.2]
  · intro i j
    have hi := abs_le.mp (hc (.inl (i,j)))
    change |s (.inl (i,j))|≤5
    cases high <;> fin_cases i <;> fin_cases j <;>
      norm_num [initial,Recall.preparation,Recall.initial] at hi ⊢ <;>
      apply abs_le.mpr <;> constructor <;> linarith [hi.1,hi.2]
  · intro i b
    have hi := abs_le.mp (hc (.inr (.inr (.inl (i,b,())))))
    change |s (.inr (.inr (.inl (i,b,()))))|≤1
    norm_num [initial,Recall.preparation,Recall.initial] at hi
    apply abs_le.mpr
    constructor <;> linarith [hi.1,hi.2]

theorem initial_in_box (high : Bool) : (initial high).val∈Active.box :=
  initial_ball_box high _ (initial high).property (by simp)

theorem reference_derivative (high : Bool) {t : ℝ} (ht : t∈Ico 0 (horizon:ℝ)) :
    HasDerivWithinAt (referencePath high) (Active.field (referencePath high t)) (Ici t) t := by
  have hd := learningReference_hasDerivWithinAt Active.regular (reference high)
    (a:=0) (b:=horizon) le_rfl le_rfl ht
    continuous_const.continuousOn continuous_const.continuousOn
  have hp : PhysicalMindState (referencePath high t) := (reference high).physical _
  change HasDerivWithinAt (referencePath high)
    (assembledDrift (Active.mind 1 0).drift after focus (referencePath high t)) (Ici t) t at hd
  rwa [Active.field_eq 1 0 _ hp] at hd

theorem reference_exp : Real.exp (410*(horizon:ℝ))≤201/200 := by
  have h := exp_le_expUpper (y:=41/10000) (by norm_num) (by norm_num)
  have hr : (expUpper (41/10000):ℝ)≤201/200 := by
    norm_num [expUpper,Finset.sum_range_succ]
  have h' : Real.exp (410*(horizon:ℝ))≤(expUpper (41/10000):ℝ) := by
    convert h using 1
    norm_num [horizon]
  exact h'.trans hr

theorem reference_gronwall {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    gronwallBound 0 410 (121/5) t≤121/410000 := by
  have h := gronwallBound_le_upper (δ:=0) (ε:=121/5) (K:=410)
    (by norm_num) (by norm_num) (by norm_num) ht reference_exp
  norm_num at h ⊢
  exact h

theorem reference_enclosure (high : Bool) {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    ‖referencePath high t-(initial high).val‖≤121/410000 := by
  have h := tube_enclosure (v:=fun _ ↦ Active.field) (x:=referencePath high)
    (y:=fun _ ↦ (initial high).val) (y':=fun _ ↦ 0) (P:={s | PhysicalMindState s})
    (a:=0) (b:=horizon) (δ:=0) (ε:=121/5) (r:=1/100) (K:=410)
    ((reference high).path.IccExtend horizon.coe_nonneg).continuous.continuousOn
    (fun _ hs ↦ reference_derivative high hs) (fun _ _ ↦ (reference high).physical _)
    continuous_const.continuousOn (fun t _ ↦ (hasDerivAt_const t _).hasDerivWithinAt)
    (fun _ _ ↦ (initial high).property)
    (fun _ _ ↦ by simpa using Active.field_norm _ (initial_in_box high))
    (fun _ _ ↦ by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs z hz
      simpa only [dist_eq_norm,NNReal.coe_ofNat] using
        Active.field_lipschitz s (initial_ball_box high s hs.2 hs.1)
          z (initial_ball_box high z hz.2 hz.1))
    (by rw [reference_initial]; simp)
    (by have h := reference_gronwall (t:=horizon) ⟨horizon.coe_nonneg,le_rfl⟩
        norm_num at h ⊢; linarith)
  have hb : ‖referencePath high t-(initial high).val‖≤ gronwallBound 0 410 (121/5) t := by
    simpa only [sub_zero,NNReal.coe_ofNat] using h t ht
  exact hb.trans (reference_gronwall ht)

theorem reference_box (high : Bool) {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    referencePath high t∈Active.box :=
  initial_ball_box high _ ((reference high).physical _)
    ((reference_enclosure high ht).trans (by norm_num))

theorem reference_displacement (high : Bool) {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    ‖referencePath high t-(initial high).val‖≤121/5*t := by
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f:=referencePath high) (f':=fun t ↦ Active.field (referencePath high t))
    (a:=0) (b:=horizon)
    ((reference high).path.IccExtend horizon.coe_nonneg).continuous.continuousOn
    (fun _ hu ↦ reference_derivative high hu)
    (fun _ hu ↦ Active.field_norm _ (reference_box high ⟨hu.1,hu.2.le⟩)) t ht
  simpa only [reference_initial,sub_zero] using h

end
end MindFormal.A595Carried.ExactRecall

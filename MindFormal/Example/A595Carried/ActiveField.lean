import MindFormal.Example.A595Carried.ActiveInstance
import MindFormal.Tools.A595Carried.BoxControl
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev State := MindState (Fin 3) 2 Unit Unit

/-- The source's estimation box, with no W/value boundary in the solver. -/
def box : Set State := {s | (∀ i,mindActivity s i∈Icc (0:ℝ) 1) ∧
  (∀ i,mindTrace s i ()∈Icc (0:ℝ) 1) ∧
  (∀ i j,|mindRelation s i j|≤5) ∧ (∀ i b,|mindValue s i b ()|≤1)}

def driveAt (i : Fin 3) (s : State) : ℝ :=
  if i=1 then 0 else before i+focus i+
    (1/10)*(Saturation.magnitude (mindValue s i 0 ())+Saturation.magnitude (mindValue s i 1 ()))
def predictAt (i : Fin 3) (s : State) : ℝ := ∑ j,mindRelation s i j*mindActivity s j
def surpriseAt (b : Fin 2) (s : State) : ℝ :=
  (if b=0 then 2 else 1)+∑ j,(mindActivity s j-2*mindTrace s j ())*mindValue s j b ()
def gainAt (s : State) : ℝ := 1+Saturation.ratio (|surpriseAt 0 s|+|surpriseAt 1 s|)
def bracketAt (i j : Fin 3) (s : State) : ℝ :=
  (1/2)*mindTrace s j ()*(driveAt i s-predictAt i s)+
    (1/2)*mindActivity s i*(mindTrace s j ()-mindRelation s i j)
def targetAt (i : Fin 3) (s : State) : ℝ :=
  normalizedTarget 1 (1/10) (fun j ↦ max (driveAt j s+predictAt j s) 0) i
def field (s : State) : State := fun c ↦ match c with
  | .inl (i,j) => gainAt s*bracketAt i j s
  | .inr (.inl i) => targetAt i s-mindActivity s i
  | .inr (.inr (.inl (i,b,_))) => mindTrace s i ()*(if b=0 then 1 else 2)*surpriseAt b s
  | .inr (.inr (.inr (i,_))) => mindActivity s i-mindTrace s i ()
def scoreSlope (s : State) : ℝ := targetAt 1 s-mindActivity s 1+
  2*mindTrace s 1 ()*(surpriseAt 0 s-surpriseAt 1 s)

theorem coordinate_control (c : Coord) {B : ℝ} (h : ∀ s∈box,|s c|≤B) :
    BoxControl box (fun s ↦ s c) B 1 := by
  refine ⟨h,fun s _ z _ ↦ ?_⟩
  simpa only [one_mul,Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (s-z) c

theorem activity_control (i : Fin 3) : BoxControl box (fun s ↦ mindActivity s i) 1 1 :=
  coordinate_control _ (fun s hs ↦ by
    change |mindActivity s i|≤1
    exact abs_le.mpr ⟨by linarith [(hs.1 i).1],(hs.1 i).2⟩)
theorem trace_control (i : Fin 3) : BoxControl box (fun s ↦ mindTrace s i ()) 1 1 :=
  coordinate_control _ (fun s hs ↦ by
    change |mindTrace s i ()|≤1
    exact abs_le.mpr ⟨by linarith [(hs.2.1 i).1],(hs.2.1 i).2⟩)
theorem relation_control (i j : Fin 3) : BoxControl box (fun s ↦ mindRelation s i j) 5 1 :=
  coordinate_control _ (fun _s hs ↦ hs.2.2.1 i j)
theorem value_control (i : Fin 3) (b : Fin 2) :
    BoxControl box (fun s ↦ mindValue s i b ()) 1 1 :=
  coordinate_control _ (fun _s hs ↦ hs.2.2.2 i b)

theorem magnitude_control (i : Fin 3) (b : Fin 2) :
    BoxControl box (fun s ↦ Saturation.magnitude (mindValue s i b ())) 1 1 := by
  constructor
  · intro s _
    exact (abs_of_nonneg (Saturation.ratio_bounds (abs_nonneg _)).1).trans_le
      (Saturation.ratio_bounds (abs_nonneg _)).2.le
  · intro s hs z hz
    have h := Saturation.magnitude_lipschitz.dist_le_mul (mindValue s i b ()) (mindValue z i b ())
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
    simpa only [one_mul] using h.trans ((value_control i b).change s hs z hz)

theorem drive_control (i : Fin 3) : BoxControl box (driveAt i) (16/5) (1/5) := by
  by_cases hi : i=1
  · subst i
    change BoxControl box (fun s ↦ driveAt 1 s) _ _
    simpa only [driveAt,ite_true] using (BoxControl.const box 0).relax (by norm_num) (by norm_num)
  · have h := ((BoxControl.const box (before i+focus i)).add
      (((magnitude_control i 0).add (magnitude_control i 1)).smul (1/10))).relax
        (show |before i+focus i|+|1/10| *(1+1)≤16/5 by
          fin_cases i <;> norm_num [before,focus] at *)
        (show 0+|1/10| *(1+1)≤1/5 by norm_num)
    change BoxControl box (fun s ↦ driveAt i s) _ _
    simpa only [driveAt,hi,ite_false] using h

theorem prediction_control (i : Fin 3) : BoxControl box (predictAt i) 15 18 := by
  have h := BoxControl.sum Finset.univ
    (fun j s ↦ mindRelation s i j*mindActivity s j) (fun _ ↦ (5:ℝ)) (fun _ ↦ (6:ℝ))
    (fun j _ ↦ by convert (relation_control i j).mul (activity_control j) (by norm_num) (by norm_num) using 1 <;> norm_num)
  change BoxControl box (fun s ↦ predictAt i s) _ _
  norm_num [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

theorem surprise_coefficient_control (j : Fin 3) :
    BoxControl box (fun s ↦ mindActivity s j-2*mindTrace s j ()) 2 3 := by
  constructor
  · intro s hs
    apply abs_le.mpr
    constructor <;> linarith [(hs.1 j).1,(hs.1 j).2,(hs.2.1 j).1,(hs.2.1 j).2]
  · intro s hs z hz
    have h := ((activity_control j).sub ((trace_control j).smul 2)).change s hs z hz
    norm_num at h
    exact h

theorem surprise_control (b : Fin 2) : BoxControl box (surpriseAt b) 8 15 := by
  have h := BoxControl.sum Finset.univ
    (fun j s ↦ (mindActivity s j-2*mindTrace s j ())*mindValue s j b ())
    (fun _ ↦ (2:ℝ)) (fun _ ↦ (5:ℝ))
    (fun j _ ↦ by
      have h := (surprise_coefficient_control j).mul (value_control j b)
        (by norm_num) (by norm_num)
      norm_num at h
      exact h)
  have h' := (BoxControl.const box (if b=0 then (2:ℝ) else 1)).add h
  change BoxControl box (fun s ↦ surpriseAt b s) _ _
  dsimp only [surpriseAt]
  apply h'.relax <;> fin_cases b <;> norm_num

theorem gain_control : BoxControl box gainAt 2 30 := by
  constructor
  · intro s _
    have h := Saturation.ratio_bounds (add_nonneg (abs_nonneg (surpriseAt 0 s)) (abs_nonneg (surpriseAt 1 s)))
    rw [gainAt,abs_of_nonneg (by linarith : 0≤1+Saturation.ratio (|surpriseAt 0 s|+|surpriseAt 1 s|))]
    linarith
  · intro s hs z hz
    have h := Saturation.ratio_lipschitz.dist_le_mul
      (|surpriseAt 0 s|+|surpriseAt 1 s|)
        (by change 0≤|surpriseAt 0 s|+|surpriseAt 1 s|; positivity)
      (|surpriseAt 0 z|+|surpriseAt 1 z|)
        (by change 0≤|surpriseAt 0 z|+|surpriseAt 1 z|; positivity)
    have h' : |(|surpriseAt 0 s|+|surpriseAt 1 s|)-(|surpriseAt 0 z|+|surpriseAt 1 z|)|≤30*‖s-z‖ := by
      calc _ = |(|surpriseAt 0 s|-|surpriseAt 0 z|)+(|surpriseAt 1 s|-|surpriseAt 1 z|)| := by ring_nf
        _ ≤ abs (|surpriseAt 0 s|-|surpriseAt 0 z|)+abs (|surpriseAt 1 s|-|surpriseAt 1 z|) := abs_add_le _ _
        _ ≤ |surpriseAt 0 s-surpriseAt 0 z|+|surpriseAt 1 s-surpriseAt 1 z| :=
          add_le_add (abs_abs_sub_abs_le_abs_sub _ _) (abs_abs_sub_abs_le_abs_sub _ _)
        _ ≤ 15*‖s-z‖+15*‖s-z‖ := add_le_add
          ((surprise_control 0).change s hs z hz) ((surprise_control 1).change s hs z hz)
        _ = _ := by ring
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
    simpa only [gainAt,add_sub_add_left_eq_sub] using h.trans h'

theorem bracket_control (i j : Fin 3) : BoxControl box (bracketAt i j) (121/10) (111/5) := by
  have h := (((trace_control j).mul ((drive_control i).sub (prediction_control i))
    (by norm_num) (by norm_num)).smul (1/2)).add
    (((activity_control i).mul ((trace_control j).sub (relation_control i j))
      (by norm_num) (by norm_num)).smul (1/2))
  convert h using 1
  · funext s
    dsimp [bracketAt]
    ring
  · norm_num
  · norm_num

theorem link_control (i j : Fin 3) :
    BoxControl box (fun s ↦ gainAt s*bracketAt i j s) (121/5) (2037/5) := by
  convert gain_control.mul (bracket_control i j) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem target_change (i : Fin 3) (s : State) (hs : s∈box) (z : State) (hz : z∈box) :
    |targetAt i s-targetAt i z| ≤ (273/5)*‖s-z‖ := by
  have h := normalizedTarget_lipschitz (g := (1/10:ℝ)) (by norm_num : (0:ℝ)<1)
    (fun j ↦ max (driveAt j s+predictAt j s) 0)
    (fun j ↦ max (driveAt j z+predictAt j z) 0)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i
  change |targetAt i s-targetAt i z|≤_ at h
  norm_num only [one_div_one,one_mul] at h
  refine h.trans ?_
  calc ∑ j : Fin 3,|max (driveAt j s+predictAt j s) 0-max (driveAt j z+predictAt j z) 0|
      ≤ ∑ _j : Fin 3,(91/5)*‖s-z‖ := Finset.sum_le_sum fun j _ ↦
        (abs_max_sub_max_le_abs _ _ _).trans (by
          have h' := ((drive_control j).add (prediction_control j)).change s hs z hz
          norm_num at h'
          exact h')
    _ = _ := by norm_num; ring

theorem activity_drift_control (i : Fin 3) :
    BoxControl box (fun s ↦ targetAt i s-mindActivity s i) 1 (278/5) := by
  constructor
  · intro s hs
    have ht := normalizedTarget_bounds 1 (1/10) (fun j ↦ max (driveAt j s+predictAt j s) 0) i
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ le_max_right _ _)
    change 0≤targetAt i s ∧ targetAt i s<1-1/10 at ht
    exact abs_le.mpr ⟨by linarith [(hs.1 i).2],by linarith [(hs.1 i).1]⟩
  · intro s hs z hz
    calc _ = |(targetAt i s-targetAt i z)-(mindActivity s i-mindActivity z i)| := by ring_nf
      _ ≤ |targetAt i s-targetAt i z|+|mindActivity s i-mindActivity z i| := abs_sub _ _
      _ ≤ (273/5)*‖s-z‖+1*‖s-z‖ := add_le_add
        (target_change i s hs z hz) ((activity_control i).change s hs z hz)
      _ = _ := by ring

theorem value_drift_control (i : Fin 3) (b : Fin 2) :
    BoxControl box (fun s ↦ mindTrace s i ()*(if b=0 then 1 else 2)*surpriseAt b s) 16 46 := by
  have h := (((trace_control i).mul (surprise_control b) (by norm_num) (by norm_num)).smul
    (if b=0 then 1 else 2)).relax
      (show |if b=0 then (1:ℝ) else 2| *(1*8)≤16 by fin_cases b <;> norm_num)
      (show |if b=0 then (1:ℝ) else 2| *(1*15+8*1)≤46 by fin_cases b <;> norm_num)
  convert h using 1
  funext s
  ring

theorem trace_drift_control (i : Fin 3) :
    BoxControl box (fun s ↦ mindActivity s i-mindTrace s i ()) 1 2 := by
  constructor
  · intro s hs
    exact abs_le.mpr ⟨by linarith [(hs.1 i).1,(hs.2.1 i).2],by linarith [(hs.1 i).2,(hs.2.1 i).1]⟩
  · intro s hs z hz
    have h := ((activity_control i).sub (trace_control i)).change s hs z hz
    norm_num at h
    exact h

theorem field_bounds (s : State) (hs : s∈box) :
    (∀ i,|field s (.inr (.inl i))|≤1) ∧
    (∀ i j,|field s (.inl (i,j))|≤121/5) ∧
    (∀ i b,|field s (.inr (.inr (.inl (i,b,()))))|≤16) ∧
    (∀ i,|field s (.inr (.inr (.inr (i,()))))|≤1) :=
  ⟨fun i ↦ (activity_drift_control i).bound s hs,
   fun i j ↦ (link_control i j).bound s hs,
   fun i b ↦ (value_drift_control i b).bound s hs,
   fun i ↦ (trace_drift_control i).bound s hs⟩

theorem field_lipschitz (s : State) (hs : s∈box) (z : State) (hz : z∈box) :
    ‖field s-field z‖≤410*‖s-z‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  rintro (⟨i,j⟩ | (i | (⟨i,b,τ⟩ | ⟨i,l⟩)))
  · exact ((link_control i j).relax le_rfl (by norm_num)).change s hs z hz
  · exact ((activity_drift_control i).relax le_rfl (by norm_num)).change s hs z hz
  · cases τ
    exact ((value_drift_control i b).relax le_rfl (by norm_num)).change s hs z hz
  · cases l
    exact ((trace_drift_control i).relax le_rfl (by norm_num)).change s hs z hz

theorem score_slope_change (s : State) (hs : s∈box) (z : State) (hz : z∈box) :
    |scoreSlope s-scoreSlope z|≤150*‖s-z‖ := by
  have h := (activity_drift_control 1).add
    (((trace_control 1).mul ((surprise_control 0).sub (surprise_control 1))
      (by norm_num) (by norm_num)).smul 2)
  have h' := h.relax le_rfl (show 278/5+|2| *(1*(15+15)+(8+8)*1)≤(150:ℝ) by norm_num)
  simpa only [scoreSlope,mul_assoc] using h'.change s hs z hz

end
end MindFormal.A595Carried.Active

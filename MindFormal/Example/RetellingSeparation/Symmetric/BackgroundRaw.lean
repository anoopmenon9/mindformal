import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundBounds
import MindFormal.Example.RetellingSeparation.Symmetric.DelayInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem ordinaryInput_background (use : Use) (t : ℝ) (i : Contents) (hi : background i) :
    ordinaryInput use t i=0 := by
  cases use <;> simp [ordinaryInput,hi.2.1,hi.2.2]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

def backgroundRaw (t : ℝ) (i : Contents) : ℝ :=
  drive (if i=primary then (level high+t/100)/10^6 else 0) 0
      (mindValue ((ℛ).state t) i)-1+∑ j, (ℛ).W t i j*(ℛ).x t j

theorem backgroundRaw_continuous (i : Contents) :
    Continuous (fun t ↦ backgroundRaw s hs G hG use sourceQuery high ω t i) := by
  have hv : Continuous (fun t ↦ mindValue ((ℛ).state t) i 0 ()) := by
    change Continuous (fun t ↦ (ℛ).state t (.inr (.inr (.inl (i,0,())))))
    fun_prop
  have hu : Continuous (fun t : ℝ ↦ if i=primary then (level high+t/100)/10^6 else 0) := by
    split_ifs <;> fun_prop
  have hd : Continuous (fun t ↦
      drive (if i=primary then (level high+t/100)/10^6 else 0) 0
        (mindValue ((ℛ).state t) i)) :=
    (hu.add continuous_const).mul
      (continuous_const.add ((Saturation.magnitude_lipschitz.continuous.comp hv).div_const 10))
  apply (hd.sub continuous_const).add
  apply continuous_finsetSum
  intro j _
  unfold PhysicalGlobalData.W PhysicalGlobalData.x mindRelation mindActivity
  fun_prop

theorem backgroundRaw_initial (i : Contents) (hi : background i) :
    backgroundRaw s hs G hG use sourceQuery high ω 0 i < 0 := by
  unfold backgroundRaw
  change drive _ 0 (mindValue ((ℛ).state 0) i)-1+
    ∑ j, mindRelation ((ℛ).state 0) i j*mindActivity ((ℛ).state 0) j < 0
  rw [experiment_initial]
  cases high <;> fin_cases i <;>
    norm_num [background,event,original,replacement] at hi <;>
    norm_num [preparation,preparedState,mindValue,mindRelation,mindActivity,
      initialValue,initialRelation,initialActivity,drive,Saturation.magnitude,Saturation.ratio,
      Fin.sum_univ_succ,level,event,rival,cue,source,otherSource,original,replacement,
      primary,acknowledgement,promptOne,promptTwo,highOne,lowOne,highTwo,lowTwo]

theorem backgroundRaw_eq_actual (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay)
    (hq : ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (i : Contents) (hi : background i) :
    backgroundRaw s hs G hG use sourceQuery high ω t i =
      actualRaw s hs G hG use sourceQuery high ω t i := by
  have hu : (ℛ).input t i=if i=primary then (level high+t/100)/10^6 else 0 := by
    rw [actual_delay_input s hs G hG use sourceQuery high ω hω t ht]
    simp [delayInput,hi.1,ordinaryInput_background use t i hi]
  unfold backgroundRaw actualRaw
  rw [hu,hq i,ite_eq_right hi.1]

theorem background_drive_bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    drive (if i=primary then (level high+t/100)/10^6 else 0) 0
      (mindValue ((ℛ).state t) i) ≤ 1/100000 := by
  have hl0 : 0 < level high := by cases high <;> norm_num [level]
  have hl : level high ≤ 2 := by cases high <;> norm_num [level]
  have ht1 : t ≤ 301 := ht.2
  have ht0 := ht.1
  by_cases hi : i=primary
  · rw [ite_eq_left hi]
    have h := (drive_bounds (u:=(level high+t/100)/10^6)
      (by positivity) (show (0:ℝ) ≤ 0 by norm_num) (mindValue ((ℛ).state t) i)).2
    linarith
  · simp [hi,drive]

end
end MindFormal.RetellingSeparation.Symmetric

import MindFormal.Chapters.Ch07.A595Carried.CT1BatteryReference
import MindFormal.Chapters.Ch07.A595Carried.CT1CarryCertificate

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1.Embedded
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- These finite positive parameters describe actual extra full-II blocks.
The split and restoration branches both extend the very same shedding
word; the no-loss control extends the original parent acquisition. -/
structure Calendar where
  singletonLevel : ℝ
  singleton_unit : singletonLevel ∈ Ioc (0 : ℝ) 1
  shedDose : ℝ
  shed_pos : 0 < shedDose
  firstDose : ℝ
  first_pos : 0 < firstDose
  secondDose : ℝ
  second_pos : 0 < secondDose
  restoreDose : ℝ
  restore_pos : 0 < restoreDose

def Calendar.words (C : Calendar) : Fin 6 → List (TrainingBlock 6) :=
  let pa := [shedding C.shedDose C.shed_pos,acquisition]
  let cleared := singleton 4 C.singletonLevel C.singleton_unit C.secondDose C.second_pos ::
    singleton 3 C.singletonLevel C.singleton_unit C.firstDose C.first_pos :: pa
  ![[acquisition],pa,childLow :: cleared,childIncrement :: childLow :: cleared,
    [acquisition,acquisition],
    block parent (by simp [parent]) (1/5) (by norm_num) C.restoreDose C.restore_pos :: pa]

theorem finite_calendar {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Calendar,∀ s i j,|idealBank (C.words s) i j-banks s i j| < ε := by
  obtain ⟨a,ha,d₀,h₀,d₁,h₁,d₂,h₂,hs⟩ := finite_stages hε
  obtain ⟨dR,hR,hr⟩ := finite_restoration d₀ h₀ hε
  let C : Calendar := ⟨a,ha,d₀,h₀,d₁,h₁,d₂,h₂,dR,hR⟩
  refine ⟨C,?_⟩
  intro s i j
  fin_cases s
  · exact hs 0 i j
  · exact hs 1 i j
  · exact hs 2 i j
  · exact hs 3 i j
  · change |idealBank [acquisition,acquisition] i j-noLoss i j| < ε
    rw [noLoss_calendar,sub_self,abs_zero]
    exact hε
  · exact hr i j

structure CommonReference where
  probe : ∀ k,ProbeReference (banks (batteryStage k)) (views (batteryView k))
    (batteryYes k) (batteryNo k)
  clearance : ℝ
  clearance_pos : 0 < clearance
  clearance_small : clearance ≤ 1/100
  clearance_margin : ∀ k,2*clearance ≤ (probe k).margin
  readStart : ℝ
  readStart_one : 1 ≤ readStart
  readStart_late : ∀ k,(probe k).deadline ≤ readStart

def CommonReference.horizon (R : CommonReference) : ℝ≥0 :=
  ⟨R.readStart+1,by linarith [R.readStart_one]⟩

theorem common_reference : Nonempty CommonReference := by
  let p := fun k ↦ Classical.choice (battery_references k)
  let δ := (Finset.univ : Finset (Fin 20)).inf' Finset.univ_nonempty
    (fun k ↦ min (1/100 : ℝ) ((p k).margin/2))
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun k _ ↦
    lt_min (by norm_num) (half_pos (p k).margin_pos))
  have hle (k : Fin 20) : δ ≤ min (1/100 : ℝ) ((p k).margin/2) :=
    Finset.inf'_le _ (Finset.mem_univ k)
  let T := ∑ k,(p k).deadline
  have hT (k : Fin 20) : (p k).deadline ≤ T :=
    Finset.single_le_sum (f := fun j ↦ (p j).deadline)
      (fun j _ ↦ (by linarith [(p j).deadline_one])) (Finset.mem_univ k)
  exact ⟨⟨p,δ,hδ,(hle 0).trans (min_le_left _ _),
    fun k ↦ by linarith [(hle k).trans (min_le_right _ _)],
    T,(p 0).deadline_one.trans (hT 0),hT⟩⟩

theorem CommonReference.accepted (R : CommonReference) (k : Fin 20)
    {t : ℝ} (ht : t ∈ Icc R.readStart R.horizon) (i : Fin 6) (hi : i ∈ batteryYes k) :
    1/50+2*R.clearance < (R.probe k).activity i t :=
  lt_of_le_of_lt (by linarith [R.clearance_margin k])
    ((R.probe k).accepted t ((R.readStart_late k).trans ht.1) i hi)

end
end MindFormal.A595Carried.CT1.Embedded

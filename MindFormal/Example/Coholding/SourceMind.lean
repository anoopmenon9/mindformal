import MindFormal.Example.Coholding.Primitives
import MindFormal.Run.FiniteReference.Residual
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: the actual finite primitives printed in 05.25. This file constructs
the mind and its two starts. A drift trajectory or reversal is not input. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Sources := CoholdingExample.Sources 3
abbrev Coord := CoordinateIndex (Fin 3) 1 Unit Unit
abbrev State := MindState (Fin 3) 1 Unit Unit

/-- 05.25's initial joint/single profile. Only the associate's row has
pre-existing relations; both incoming item rows and all values are zero. -/
def initialQ (joint : Bool) (ε : ℚ) : Coord → ℚ
  | .inl (i,j) => if i = 2 then if j = 2 then 1/10 else ε else 0
  | .inr (.inl i) => if joint = true ∨ i = 0 then 1/10 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i,_))) => if joint = true ∨ i = 0 then 1/10 else 0

/-- Constant physical inputs. With the first native focus on a, the full
drive is ε on a, and ε on b in the joint arm. The input is prescribed,
whereas native focus must still be derived. -/
def inputQ (joint : Bool) (ε : ℚ) : Fin 3 → ℚ :=
  ![ε-ε^2, if joint then ε else 0, 0]

/-- The source's complete rational I--V/D4 instance, before choosing a
strictly positive innovation amplitude. There are 15 original independent
sources: nine links, three activities and three scalar values. -/
def data (joint : Bool) (ε : ℚ) : RationalMind 3 1 Unit Unit Sources where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := ε/6
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := ε^2
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := {0,1}
  primary := {0,1}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ decide (i ≠ 2)
  awarenessBar := 1/20
  attentionBar := 1/20
  actionBar := 1
  pause := fun _ ↦ 1
  loading := CoholdingExample.rationalLoading
  start := initialQ joint ε
  schedule := [⟨40*ε, fun i ↦ [inputQ joint ε i], fun i ↦ if i = 0 then 1 else 0⟩]

/-- All finite admission conditions, including every required nonzero
innovation, follow from the printed constants. No preparation or behavior
certificate is a premise. -/
theorem data_admissible (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100) :
    (data joint ε).Admissible := by
  constructor
  · simp [data]
  · intro t; cases t; simp [data]
  · simp [data]
  · intro l; cases l; simp [data]
  · norm_num [data]
  · norm_num [data]
  · change 0 < ε/6; positivity
  · change ε/6 < 1; linarith
  · norm_num [data]
  · norm_num [data]
  · exact le_rfl
  · intro b; norm_num [data]
  · intro t; norm_num [data]
  · intro t t' _; exact Subsingleton.elim _ _
  · intro l; norm_num [data]
  · intro l l' _; exact Subsingleton.elim _ _
  · norm_num [data]
  · change 0 < ε^2; positivity
  · intro l; norm_num [data]
  · intro b i; norm_num [data]
  · norm_num [data]
  · intro t b; norm_num [data]
  · exact le_rfl
  · exact Set.Subset.rfl
  · norm_num [data]
  · norm_num [data]
  · norm_num [data]
  · intro c; norm_num [data]
  · intro i; exact ⟨.inr (.inl i), by simp [data,CoholdingExample.rationalLoading]⟩
  · intro i j; exact ⟨.inl (i,j), by simp [data,CoholdingExample.rationalLoading]⟩
  · intro i t; exact ⟨0,.inr (.inr (i,0,t)), by
      simp [data,CoholdingExample.rationalLoading]⟩
  · intros; rfl

def mind (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100) (e : ℝ) :
    EquationInstance 3 1 Unit Unit Sources :=
  (data joint ε).toInstance (data_admissible joint ε hε hs) e

theorem admitted (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    {e : ℝ} (he : 0 < e) : InstanceAdmission (mind joint ε hε hs e) :=
  (data joint ε).admission (data_admissible joint ε hε hs) he

/-- The complete physical initial state is independent of the noise size. -/
def start (joint : Bool) (ε : ℚ) : PhysicalState 3 1 Unit Unit :=
  ⟨fun c ↦ initialQ joint ε c, by
    constructor
    · intro i; change 0 ≤ ((if joint = true ∨ i = 0 then 1/10 else 0 : ℚ) : ℝ)
      split_ifs <;> norm_num
    · intro i l; change 0 ≤ ((if joint = true ∨ i = 0 then 1/10 else 0 : ℚ) : ℝ)
      split_ifs <;> norm_num⟩

theorem initial_rows (joint : Bool) (ε : ℚ) :
    (∀ j, mindRelation (start joint ε).val 0 j = 0) ∧
    (∀ j, mindRelation (start joint ε).val 1 j = 0) ∧
    mindRelation (start joint ε).val 2 0 = ε ∧
    mindRelation (start joint ε).val 2 1 = ε ∧
    mindRelation (start joint ε).val 2 2 = 1/10 ∧
    (∀ i b t, mindValue (start joint ε).val i b t = 0) := by
  simp [mindRelation,mindValue,start,initialQ]

theorem source_count : Fintype.card Sources = 15 ∧ Fintype.card Coord = 18 := by
  decide +kernel

/-- The rational data install the complete reward, not a zero-value
writer. The sensed primary set is precisely a,b. -/
theorem reward (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (u : Fin 3 → ℝ) (b : Fin 1) :
    (mind joint ε hε hs e).drift.reward u b = u 0+u 1 := by
  change (∑ i : {i // i ∈ (data joint ε).primary},
    ((data joint ε).delivery b i.val : ℝ)*u i.val) = _
  rw [Finset.sum_coe_sort (data joint ε).primary
    (fun i ↦ ((data joint ε).delivery b i : ℝ)*u i)]
  simp [data]

theorem drive (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e u q : ℝ) (v : Fin 1 → Unit → ℝ) :
    (mind joint ε hε hs e).drift.drive u q v = u+(ε : ℝ)^2*q := by
  simp [mind,RationalMind.toInstance,EquationInstance.drift,data]

theorem native_guards (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (z : PhysicalState 3 1 Unit Unit) (i : Fin 3) :
    (mind joint ε hε hs e).reads.guards true z i =
      min (mindActivity z.val i-1/20) (mindActivity z.val i-1/20) ∧
    (mind joint ε hε hs e).reads.guards false z i =
      (if i ≠ 2 then mindActivity z.val i-1 else -1) := by
  simp [mind,RationalMind.toInstance,data,PhysicalNativeReads.guards,
    RationalMind.readMap,linearRead,physicalReadState]

end
end MindFormal.CoholdingSource

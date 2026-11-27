import MindFormal.Equations.RationalMind
import MindFormal.Run.A595Carried.Episodes
import MindFormal.Run.A641Practice.CoordinateBound
import MindFormal.Run.A641Practice.FiniteActivity
import MindFormal.Run.A641Practice.ShortNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630MenuSearch.Launch
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
abbrev Coord := CoordinateIndex (Fin 7) 1 Unit Unit
abbrev State := MindState (Fin 7) 1 Unit Unit

def writeRate : ℝ := 1 / 1000000000000
def pulseSize : ℝ := 1 / 10000000000
def allowance : ℝ := 1 / 1000000000000
def horizon : ℝ≥0 := 8

/-- Paragraph 9's full seven-content admitted family. All 63 required
activity/relation/value innovations are positive and constant; the seven
D4 trace rows are zero. Every native focus mode is allowed. -/
def data : RationalMind 7 1 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1 / 10
  g := 1 / 20
  β := 1 / 2
  η := fun _ ↦ 1 / 1000000000000
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1 / 10000000000
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ i ↦ if i=6 then 1 else 0
  response := fun _ _ ↦ 1
  gainFloor := 1 / 1000000000000
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {6}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1 / 50
  attentionBar := 1 / 50
  actionBar := 1 / 50
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by
  constructor <;> (try dsimp only [data]) <;> decide +kernel

def mind (noise : ℝ) : EquationInstance 7 1 Unit Unit Coord :=
  data.toInstance data_admissible noise

theorem admitted {noise : ℝ} (hn : 0 < noise) : InstanceAdmission (mind noise) :=
  data.admission data_admissible hn

def input (i : Fin 7) : ℝ := if i.val < 5 then 1 / 100 else 131 / 350
def links (i j : Fin 7) : ℝ :=
  if i.val < 5 ∧ j.val < 5 then 5 / 2 else if 5 ≤ i.val ∧ 5 ≤ j.val then 1 / 10 else 0
def initial (two : Bool) : PhysicalState 7 1 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => links i j
    | .inr (.inl i) => if i.val < 5 then
        (if i=0 ∨ (two=true ∧ i=1) then 1 / 50 else 0) else 53 / 140
    | _ => 0,
    by constructor <;> intro i <;> (try intro l) <;> cases two <;> fin_cases i <;>
      norm_num [mindActivity,mindTrace]⟩

theorem initial_W (two : Bool) (i j : Fin 7) :
    mindRelation (initial two).val i j = links i j := rfl
theorem initial_x (two : Bool) (i : Fin 7) :
    mindActivity (initial two).val i = if i.val < 5 then
      (if i=0 ∨ (two=true ∧ i=1) then 1 / 50 else 0) else 53 / 140 := rfl
theorem initial_trace (two : Bool) (i : Fin 7) : mindTrace (initial two).val i () = 0 := rfl

def program : A595Carried.InputProgram 7 where
  read := fun _ ↦ input
  measurable := measurable_const
  bound := 1
  bound_nonneg := by norm_num
  bounded := fun _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ)≤1)).mpr
    (fun i ↦ by fin_cases i <;> norm_num [input])
  nonnegative := fun _ i ↦ by fin_cases i <;> norm_num [input]

theorem amplitude_eq (noise : ℝ) (z : InstanceArguments 7 1 Unit Unit) (c j : Coord) :
    (mind noise).amplitude z c j =
      match c with
      | .inr (.inr (.inr _)) => 0
      | _ => if j=c then noise else 0 := by
  rcases c with c | (c | (c | c)) <;>
    simp only [mind, RationalMind.toInstance, data] <;> (try split_ifs) <;> ring

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (two : Bool) :
    StateExperiment Ω 7 1 Unit Unit Coord :=
  A595Carried.episodeExperiment (mind noise) (admitted hn) B hB program
    (fun _ i hi ↦ by change i ∉ data.sensed at hi; simp [data] at hi)
    (initial two) ⟨0,0,0,horizon⟩ (fun _ ↦ noise) (fun _ ↦ hn) (by
      intro z _ c
      simp only [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [sq_nonneg])

theorem actual_initial {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (two : Bool) (ω : Ω) :
    ((experiment B hB noise hn two).supportHistory ω).state 0 = (initial two).val :=
  physicalGlobal_state_zero _

def relationBank (s : State) : Fin 7 × Fin 7 → ℝ := fun p ↦ mindRelation s p.1 p.2
def newTotal (s : State) : ℝ := ∑ k : Fin 5, mindActivity s (Fin.castLE (by decide) k)
def oldTotal (s : State) : ℝ := mindActivity s 5 + mindActivity s 6

theorem initial_new (two : Bool) : newTotal (initial two).val = if two then 1 / 25 else 1 / 50 := by
  cases two <;> norm_num [newTotal, initial, mindActivity, Fin.sum_univ_succ]

theorem parameters (noise : ℝ) :
    (mind noise).drift.activity.ν = 1 ∧ (mind noise).drift.activity.σ = 1 / 10 ∧
      (mind noise).drift.activity.g = 1 / 20 := by
  norm_num [mind, EquationInstance.drift, RationalMind.toInstance, data]

theorem relation_field (noise : ℝ) (s : State) (u q : Fin 7 → ℝ)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i j : Fin 7) :
    |assembledDrift (mind noise).drift u q s (.inl (i,j))| ≤
      2*writeRate + 4*writeRate*‖relationBank s‖ := by
  have hW (a b : Fin 7) : |mindRelation s a b| ≤ ‖relationBank s‖ := by
    simpa only [relationBank, Real.norm_eq_abs] using norm_le_pi_norm (relationBank s) (a,b)
  have hp : |∑ l, mindRelation s i l * mindActivity s l| ≤ 7*‖relationBank s‖ := by
    calc
      _ ≤ ∑ l, |mindRelation s i l * mindActivity s l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 7, ‖relationBank s‖ := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul, abs_of_nonneg (hx l).1]
        exact (mul_le_mul_of_nonneg_right (hW i l) (hx l).1).trans
          (mul_le_of_le_one_right (norm_nonneg _) (hx l).2)
      _ = _ := by simp
  have hq0 : 0 ≤ q i := by rcases hq i with h | h <;> norm_num at h <;> linarith
  have hq1 : q i ≤ 1 := by rcases hq i with h | h <;> norm_num at h <;> linarith
  have hp0 : 0 ≤ pulseSize := by norm_num [pulseSize]
  have hp1 : pulseSize ≤ 1 := by norm_num [pulseSize]
  have hd : |u i + pulseSize*q i| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (hu i).1 (mul_nonneg hp0 hq0))]
    have hh : pulseSize*q i ≤ 1 := (mul_le_mul_of_nonneg_left hq1 hp0).trans
      (by simpa only [mul_one] using hp1)
    linarith [(hu i).2]
  have hpred := abs_sub (u i + pulseSize*q i) (∑ l, mindRelation s i l * mindActivity s l)
  have hbind := abs_sub (mindTrace s j ()) (mindRelation s i j)
  have hC : |mindTrace s j ()| ≤ 1 := by rw [abs_of_nonneg (hr j).1]; exact (hr j).2
  have hX : |mindActivity s i| ≤ 1 := by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
  have hraw : assembledDrift (mind noise).drift u q s (.inl (i,j)) =
      ((1 / 2)*mindTrace s j ()*(u i + pulseSize*q i-
        ∑ l, mindRelation s i l*mindActivity s l) +
        (1 / 2)*mindActivity s i*(mindTrace s j ()-mindRelation s i j))*writeRate := by
    norm_num [assembledDrift, mind, EquationInstance.drift, RationalMind.toInstance,
      data, pulseSize, writeRate]
  rw [hraw, abs_mul, abs_of_nonneg (by norm_num [writeRate] : 0 ≤ writeRate)]
  have hterm1 : |(1 / 2)*mindTrace s j ()*(u i + pulseSize*q i-
      ∑ l, mindRelation s i l*mindActivity s l)| ≤ (1 / 2)*(2+7*‖relationBank s‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul (by nlinarith) (hpred.trans (add_le_add hd hp)) (abs_nonneg _) (by norm_num)
  have hterm2 : |(1 / 2)*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| ≤
      (1 / 2)*(1+‖relationBank s‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul (by nlinarith) (hbind.trans (add_le_add hC (hW i j)))
      (abs_nonneg _) (by norm_num)
  have hsum := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hw : 0 ≤ writeRate := by norm_num [writeRate]
  apply (mul_le_mul_of_nonneg_right hsum hw).trans
  nlinarith

end
end MindFormal.A630MenuSearch.Launch

import MindFormal.Equations.A876HistoryRepair.Plateau

set_option linter.style.header false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set RetellingSeparation
open scoped NNReal

abbrev ClockCoord := CoordinateIndex (Fin 2) 2 Unit Unit
abbrev ClockState := MindState (Fin 2) 2 Unit Unit

def clockData : RationalMind 2 2 Unit Unit (Fin 3) where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/4
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 0
  delivery := fun b i ↦ if b = 0 ∧ i = 1 then 1 else 0
  response := fun b j ↦ if b = j then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 0
  attentionValue := fun b _ ↦ if b = 0 then 1 else -1
  outputActivity := 0
  outputValue := fun b _ ↦ if b = 0 then 1 else -1
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 7/4
  actionBar := 7/4
  pause := fun _ ↦ 4
  loading := fun c j ↦ match c with
    | .inl _ => if j = 1 then 1 else 0
    | .inr (.inl _) => if j = 0 then 1 else 0
    | .inr (.inr (.inl _)) => if j = 2 then 1 else 0
    | .inr (.inr (.inr _)) => 0
  start := fun c ↦ match c with
    | .inr (.inl _) => 1
    | .inr (.inr (.inl (i,b,_))) => if i = 1 ∧ b = 0 then -2 else 0
    | .inr (.inr (.inr _)) => 1
    | _ => 0
  schedule := []

theorem clockData_admissible : clockData.Admissible := by
  constructor <;> norm_num [clockData]

/-- The input cap frees the second sensed channel for primary delivery
while preserving D4's strict attended increment. Neither state nor noise
is capped. The moving trace uses a C1 plateau, not a held trace. -/
def clockMind : EquationInstance 2 2 Unit Unit (Fin 3) :=
  { clockData.toInstance clockData_admissible 1 with
    drive := fun u q _ ↦ min u 1 + q
    presence := plateauPresence }

theorem clockMind_admission : InstanceAdmission clockMind := by
  have h := clockData.admission clockData_admissible (e := 1) (by norm_num)
  have hd (q : ℝ) : LocallyLipschitz (fun z : ℝ × (Fin 2 → Unit → ℝ) ↦
      min z.1 1 + q) :=
    ((LipschitzWith.prod_fst.min_const 1).add (LipschitzWith.const q)).locallyLipschitz
  have hd' : LocallyLipschitz (fun z : ℝ × ℝ × (Fin 2 → Unit → ℝ) ↦
      min z.1 1 + z.2.1) :=
    ((LipschitzWith.prod_fst.min_const 1).add
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)).locallyLipschitz
  have hg : ∃ G : ℝ, 0 ≤ G ∧ ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ),
      ∀ v : Fin 2 → Unit → ℝ, |min u 1 + q| ≤ G*(1+u+‖v‖) := by
    refine ⟨1,by norm_num,fun u hu q hq v ↦ ?_⟩
    have hm : 0 ≤ min u 1 := le_min hu (by norm_num)
    have hq0 : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
    have hq1 : q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
    rw [abs_of_nonneg (add_nonneg hm hq0)]
    nlinarith [min_le_left u (1:ℝ),norm_nonneg v]
  refine { h with
    regular := {h.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (hd q) _
      presence := lipschitzOnBalls_of_locallyLipschitz plateauPresence_local _
      drive_growth := hg}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz hd' _
    presence_differentiable := fun r _ ↦
      (plateauPresence_deriv r).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := plateauPresence_derivative_regular
    presence_growth := plateauPresence_growth
    drive_nonnegative := ?_
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    drive_magnitude_bounded := fun u _ q _ _ _ _ ↦ ⟨|min u 1 + q|,fun _ ↦ le_rfl⟩
    drive_zero := fun _ ↦ by norm_num [clockMind]
    presence_nonnegative := fun r _ ↦ (step_bounds (r ())).1
    presence_monotone := fun r _ s _ hrs ↦ step_monotone (hrs ())
    presence_zero := step_of_nonpos (by norm_num : (0:ℝ) ≤ 0) }
  · intro u hu q hq v
    have hq0 : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
    exact add_nonneg (le_min hu (by norm_num)) hq0
  · intro q _ v u _ u' _ huu'
    change min u 1 + q ≤ min u' 1 + q
    linarith [min_le_min huu' (le_refl (1:ℝ))]
  · intro u _ v
    change min u 1 + 0 < min u 1 + 1
    linarith

def clockConstant : ConstantInstanceNoise clockMind :=
  ⟨fun c j ↦ (clockData.loading c j : ℝ),fun _ ↦ by
    funext c j
    simp only [clockMind,RationalMind.toInstance,one_mul]⟩

def clockStartValue : ClockState :=
  fun c ↦ match c with
    | .inr (.inl _) => 1
    | .inr (.inr (.inl (i,b,_))) => if i = 1 ∧ b = 0 then -2 else 0
    | .inr (.inr (.inr _)) => Real.exp 6
    | _ => 0

theorem clockStart_physical : PhysicalMindState clockStartValue := by
  constructor <;> intros <;>
    simp [clockStartValue,mindActivity,mindTrace,(Real.exp_pos (6:ℝ)).le]

def clockRead (s : ClockState) (i : Fin 2) : ℝ :=
  mindValue s i 0 () - mindValue s i 1 ()

theorem clock_reads (z : NativeReadState 2 Unit) :
    clockMind.reads.attention z = z.val.2 0 () - z.val.2 1 () ∧
    clockMind.reads.output z = z.val.2 0 () - z.val.2 1 () := by
  simp [clockMind,RationalMind.toInstance,RationalMind.readMap,
    linearRead_apply,clockData,Fin.sum_univ_two,sub_eq_add_neg]

end
end MindFormal.A876HistoryRepair

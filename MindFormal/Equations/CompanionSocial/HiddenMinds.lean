import MindFormal.Equations.RationalMind

set_option linter.style.header false

namespace MindFormal.CompanionSocial.HiddenMinds
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- One common sensed/primary port and k additional nonsensed contents.
Both value elements and all W/activity rows have positive constant loading
against ONE original standard Brownian source (permitted correlated rows).
ReLU, R=r, c=r, D=u+q, M=1, identity response, and Y=x retain the full
pool, II/III/D4 and native focus. Only the output read is bounded below. -/
def rational (k : ℕ) : RationalMind (k + 1) 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 2
  β := 1 / 2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := {0}
  primary := {0}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun b _ ↦ if b = 0 then 1 else -1
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 1
  actionBar := 2
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => (k : ℚ) + 1
  start := fun _ ↦ 1
  schedule := []

theorem admissible (k : ℕ) : (rational k).Admissible := by
  constructor <;> norm_num [rational] <;> positivity

def rawOutput : C(NativeReadState 2 Unit, ℝ) :=
  RationalMind.readMap 1 (fun b _ ↦ if b = 0 then 1 else -1)

def output : C(NativeReadState 2 Unit, ℝ) :=
  ⟨fun z ↦ max (min (rawOutput z) 1) (-1),
    (rawOutput.continuous.min continuous_const).max continuous_const⟩

theorem output_abs_le (z : NativeReadState 2 Unit) : |output z| ≤ 1 :=
  abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩

def mind (k : ℕ) : EquationInstance (k + 1) 2 Unit Unit Unit :=
  { (rational k).toInstance (admissible k) 1 with
    reads := { ((rational k).toInstance (admissible k) 1).reads with output := output } }

theorem admission (k : ℕ) : InstanceAdmission (mind k) := by
  have hr := RationalMind.readMap_properties (n := 2) (T := Unit)
    1 (fun b _ ↦ if b = 0 then 1 else -1) (by norm_num)
  have hl := (hr.1.min_const 1).max_const (-1)
  refine { (rational k).admission (admissible k) (by norm_num : (0 : ℝ) < 1) with
    output_bounded_lipschitz := fun _ _ ↦ ⟨_, hl.lipschitzOnWith⟩
    output_lipschitz := hl.locallyLipschitz
    output_growth := ?_
    output_activity_monotone := ?_
    output_value_monotone := ?_ }
  · refine ⟨1, by norm_num, fun z ↦ ?_⟩
    exact (output_abs_le z).trans (by nlinarith [norm_nonneg z.val])
  · intro v x y hxy
    exact max_le_max_right (-1) (min_le_min_right 1 (hr.2.2.1 v hxy))
  · intro b t
    rcases hr.2.2.2 b t with hm | hm
    · exact Or.inl (fun x v r s h ↦
        max_le_max_right (-1) (min_le_min_right 1 (hm x v h)))
    · exact Or.inr (fun x v r s h ↦
        max_le_max_right (-1) (min_le_min_right 1 (hm x v h)))

theorem output_below (z : NativeReadState 2 Unit) : output z < 2 :=
  ((le_abs_self (output z)).trans (output_abs_le z)).trans_lt (by norm_num)

/-- The read varies with both actual activity and actual signed value;
the action suppression does not freeze the native output map. -/
theorem output_varies :
    output ⟨(0, 0), le_rfl⟩ = 0 ∧
    output ⟨(1 / 2, 0), by norm_num⟩ = 1 / 2 ∧
    output ⟨(0, fun b _ ↦ if b = 0 then 1 / 2 else 0), le_rfl⟩ = 1 / 2 := by
  norm_num [output, rawOutput, RationalMind.readMap, linearRead_apply, Fin.sum_univ_two]

def constant (k : ℕ) : ConstantInstanceNoise (mind k) :=
  ⟨(mind k).amplitude (0, 0, 0), fun _ ↦ rfl⟩

/-- Original innovation bill: activity, every W, and BOTH value rows
load the same original source with positive size k+1; traces load zero. -/
theorem innovation_bill (k : ℕ) :
    (∀ z i, (mind k).amplitude z (.inr (.inl i)) () = (k : ℝ) + 1) ∧
    (∀ z i j, (mind k).amplitude z (.inl (i, j)) () = (k : ℝ) + 1) ∧
    (∀ z i b t, (mind k).amplitude z (.inr (.inr (.inl (i, b, t)))) () = (k : ℝ) + 1) ∧
    (∀ z i l, (mind k).amplitude z (.inr (.inr (.inr (i, l)))) () = 0) := by
  simp [mind, RationalMind.toInstance, rational]

end
end MindFormal.CompanionSocial.HiddenMinds

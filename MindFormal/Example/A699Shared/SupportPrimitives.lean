import MindFormal.Example.PageReductions.FlatFamily
import MindFormal.Run.ConstantAdapter
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SameSupport
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 2) 1 Unit Unit
abbrev State := MindState (Fin 2) 1 Unit Unit
abbrev Scale := {e : ℝ // 0 < e}

def unitScale : Scale := ⟨1, by norm_num⟩
def bar : ℝ := 1 / 50
def deadline : ℝ≥0 := 1 / 400
def radius : ℝ := 1 / 200

/-- The joint experiment shares every exchanged activity/relation/value
innovation; the independent experiment uses the original coordinate basis.
Every noisy marginal has the same strictly positive size. -/
def source (joint : Bool) (c : Coord) : Coord :=
  if joint then match c with
    | .inl _ => .inl (0, 0)
    | .inr (.inl _) => .inr (.inl 0)
    | .inr (.inr (.inl _)) => .inr (.inr (.inl (0, 0, ())))
    | .inr (.inr (.inr _)) => .inr (.inr (.inr (0, ())))
  else c

/-- Explicit homogeneous CT1 primitives: both structural writers, identity
value response, rate one traces, no primary delivery and constant gain.
The two contents serve as represented features and formed wholes (the
source permits overlap). The prepared incoming rows and traces are one;
both activities and all values start at zero. -/
def flat (joint : Bool) (e : Scale) : PageReductions.Flat.Parameters 2 where
  activity := ⟨1, 17 / 1000, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  β := 9 / 10
  focus := 1 / 8
  residue := 0
  gain := 1
  rate := 1
  saturated := false
  κ := 0
  awareness := bar
  attention := 1
  action := bar
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1
  noise := fun _ ↦ e.val
  source := source joint
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := by norm_num [bar]
  pause_pos := fun _ ↦ by norm_num
  noise_pos := fun _ ↦ e.property
  κ_nonnegative := fun _ _ ↦ le_rfl

/-- Native attention is unqualified by its actual zero read; action reads
remain activity. All choices apart from the original loading are shared. -/
def mind (joint : Bool) (e : Scale) : EquationInstance 2 1 Unit Unit Coord :=
  { PageReductions.Flat.mind (flat joint e) with
    reads := {
      attention := 0
      output := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
      outputs := fun _ ↦ true
      awarenessBar := bar
      attentionBar := 1
      actionBar := bar } }

theorem admission (joint : Bool) (e : Scale) : InstanceAdmission (mind joint e) := by
  let h := PageReductions.Flat.admission (flat joint e)
  refine { h with
    attention_bounded_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
    attention_lipschitz := (LipschitzWith.const 0).locallyLipschitz
    attention_growth := ⟨0, le_rfl, fun _ ↦ by simp [mind]⟩
    attention_activity_monotone := fun _ _ _ _ ↦ le_rfl
    attention_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl) }

def noise (joint : Bool) (e : Scale) : ConstantInstanceNoise (mind joint e) :=
  ⟨PageReductions.Flat.matrix (flat joint e), fun _ ↦ rfl⟩

def startValue : State
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => 1

def start : PhysicalState 2 1 Unit Unit :=
  ⟨startValue, ⟨fun _ ↦ le_rfl, fun _ _ ↦ by change (0 : ℝ) ≤ 1; norm_num⟩⟩

/-- The entering full-pool target exceeds the positive bar. This is an
evaluation at the entering state, not a frozen target during the run. -/
theorem entering_target (joint : Bool) (e : Scale) (i : Fin 2) :
    bar < normalizedTarget (mind joint e).activity.σ (mind joint e).activity.g
      (assembledInputs (canonicalPresenceData (mind joint e).drift)
        (fun _ ↦ 1) 0 startValue) i := by
  have hu : assembledInputs (canonicalPresenceData (mind joint e).drift)
      (fun _ ↦ 1) 0 startValue = fun _ ↦ 1 := by
    funext j
    change max (1 + (1 / 8 : ℝ) * 0 + 0 * 1 + ∑ _ : Fin 2, (1 : ℝ) * 0) 0 = 1
    norm_num
  rw [hu]
  norm_num [normalizedTarget, pool, mind, flat, PageReductions.Flat.mind, bar, Fin.sum_univ_two]

end
end MindFormal.A699Shared.SameSupport

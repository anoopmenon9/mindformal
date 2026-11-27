import MindFormal.Example.PageReductions.FlatFamily
import MindFormal.Run.ConstantAdapter
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 2) 1 Unit Unit
abbrev State := MindState (Fin 2) 1 Unit Unit

/-- Primitive parameters of RP19 with unrestricted admitted activity cutoff.
Unlike the installed zero-target specialization, this family permits the
strictly positive held target required by the thin-margin counterexample.
The equal deterministic input may vary
in time; its finite-horizon bounds are primitive world data. Relations and values
start at arbitrary equal signed levels, traces at an arbitrary equal physical
level. The required innovations all have strictly positive loading. -/
structure Parameters where
  activity : ActivityParameters
  γD : ℝ
  γR : ℝ
  γW : ℝ
  η : ℝ
  τ : ℝ
  rate : ℝ
  G : ℝ
  σR : ℝ
  σV : ℝ
  β : ℝ
  γD_pos : 0 < γD
  γR_pos : 0 < γR
  γW_pos : 0 < γW
  η_pos : 0 < η
  τ_pos : 0 < τ
  rate_pos : 0 < rate
  G_pos : 0 < G
  σR_pos : 0 < σR
  σV_pos : 0 < σV
  β_pos : 0 < β
  β_lt_one : β < 1
  input : ℝ → ℝ
  input_measurable : Measurable input
  input_nonnegative : ∀ t, 0 ≤ t → 0 ≤ input t
  input_bounded : ∀ H : ℝ, 0 ≤ H → ∃ U : ℝ, 0 ≤ U ∧
    ∀ t ∈ Icc 0 H, |input t| ≤ U
  r₀ : ℝ
  W₀ : ℝ
  v₀ : ℝ
  r₀_nonnegative : 0 ≤ r₀
  level : ℝ
  level_pos : 0 < level
  pause : Bool → ℝ
  pause_pos : ∀ c, 0 < pause c

/-- Both contents are primary and both feed the one scalar reward. -/
def delivery : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  LinearMap.pi fun _ : Fin 1 ↦
    (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj (1 : Fin 2)

/-- Three distinct coordinates of the original independent source basis.
All activities, all relations, and all values respectively share these sources. -/
def source : Coord → Coord
  | .inr (.inl _) => .inr (.inl 0)
  | .inl _ => .inl (0,0)
  | .inr (.inr (.inl _)) => .inr (.inr (.inl (0,0,())))
  | .inr (.inr (.inr _)) => .inr (.inr (.inr (0,())))

def loading (P : Parameters) : Coord → ℝ
  | .inr (.inl _) => P.G
  | .inl _ => P.σR
  | .inr (.inr (.inl _)) => P.σV
  | .inr (.inr (.inr _)) => P.G

/-- The already verified linear primitive interface is used only at identical
formulas. The scalar horizon, learning rate and native attention are set below. -/
def flat (P : Parameters) : PageReductions.Flat.Parameters 2 where
  activity := P.activity
  β := P.β
  focus := P.γD
  residue := P.γR
  gain := P.γW
  rate := P.rate
  saturated := false
  κ := delivery
  awareness := 0
  attention := 1
  action := P.level
  outputs := fun _ ↦ true
  pause := P.pause
  noise := loading P
  source := source
  β_pos := P.β_pos
  β_lt_one := P.β_lt_one
  focus_pos := P.γD_pos
  gain_pos := P.γW_pos
  rate_pos := P.rate_pos
  awareness_nonneg := le_rfl
  pause_pos := P.pause_pos
  noise_pos := by
    intro c
    rcases c with c | (c | (c | c))
    · exact P.σR_pos
    · exact P.G_pos
    · exact P.σV_pos
    · exact P.G_pos
  κ_nonnegative := fun u hu _ ↦ add_nonneg (hu 0) (hu 1)

/-- RP19's full I--V instance. II retains both writers and III its full residual;
the focus read is identically zero, rather than a supplied pulse schedule. -/
def mind (P : Parameters) : EquationInstance 2 1 Unit Unit Coord :=
  { PageReductions.Flat.mind (flat P) with
    η := fun _ ↦ P.η
    τ := fun _ ↦ P.τ
    reads := {
      attention := 0
      output := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
      outputs := fun _ ↦ true
      awarenessBar := 0
      attentionBar := 1
      actionBar := P.level } }

theorem admission (P : Parameters) : InstanceAdmission (mind P) := by
  let h := PageReductions.Flat.admission (flat P)
  refine { h with
    learning_positive := fun _ ↦ P.η_pos
    horizon_positive := fun _ ↦ P.τ_pos
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    regular := {
      transform := h.regular.transform
      drive := h.regular.drive
      residue := h.regular.residue
      presence := h.regular.presence
      reward := h.regular.reward
      response := h.regular.response
      gain := h.regular.gain
      beta_nonnegative := h.regular.beta_nonnegative
      beta_le_one := h.regular.beta_le_one
      drive_growth := h.regular.drive_growth
      reward_growth := h.regular.reward_growth
      response_growth := h.regular.response_growth
      gain_bound := h.regular.gain_bound }
    attention_bounded_lipschitz := fun _ _ ↦ ⟨0,(LipschitzWith.const 0).lipschitzOnWith⟩
    attention_lipschitz := (LipschitzWith.const 0).locallyLipschitz
    attention_growth := ⟨0,le_rfl,fun _ ↦ by simp [mind]⟩
    attention_activity_monotone := fun _ _ _ _ ↦ le_rfl
    attention_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl) }

def constantNoise (P : Parameters) : ConstantInstanceNoise (mind P) :=
  ⟨PageReductions.Flat.matrix (flat P),fun _ ↦ rfl⟩

def startValue (P : Parameters) : State
  | .inl _ => P.W₀
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => P.v₀
  | .inr (.inr (.inr _)) => P.r₀

def start (P : Parameters) : PhysicalState 2 1 Unit Unit :=
  ⟨startValue P,⟨fun _ ↦ le_rfl,fun _ _ ↦ P.r₀_nonnegative⟩⟩

end
end MindFormal.A699Shared.CommonNoise

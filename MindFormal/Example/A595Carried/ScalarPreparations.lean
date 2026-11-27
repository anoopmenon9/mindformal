import MindFormal.Example.BaseInstance
import MindFormal.Run.A595Carried.Episodes
import MindFormal.Equations.RationalMind
import MindFormal.Run.A595Carried.Mean
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- RC6's one-content model has a live linear trace, both writers,
identity III, primary delivery, and three independent positive innovations. -/
def scalarData : RationalMind 1 1 Unit Unit (Fin 3) where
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
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1/2
  attentionBar := 1
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inl _ => if j = 0 then 1 else 0
    | .inr (.inl _) => if j = 1 then 1 else 0
    | .inr (.inr (.inl _)) => if j = 2 then 1 else 0
    | .inr (.inr (.inr _)) => 0
  start := fun _ ↦ 0
  schedule := []

theorem scalarData_admissible : scalarData.Admissible := by decide +kernel

def scalarMind (β ε : ℝ) : EquationInstance 1 1 Unit Unit (Fin 3) :=
  {scalarData.toInstance scalarData_admissible ε with β := β}

theorem scalarMind_admitted {β ε : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) :
    InstanceAdmission (scalarMind β ε) := by
  let A := scalarData.admission scalarData_admissible hε
  exact {A with
    binding_positive := hβ
    binding_lt_one := hβ1
    regular := {A.regular with beta_nonnegative := hβ.le, beta_le_one := hβ1.le}}

def scalarState (w : ℝ) : MindState (Fin 1) 1 Unit Unit :=
  Sum.elim (fun _ ↦ w) (Sum.elim (fun _ ↦ 1/4)
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ w)))

def scalarPreparation (w : ℝ) (hw : 0 ≤ w) : PhysicalState 1 1 Unit Unit :=
  ⟨scalarState w, by
    constructor <;> intros <;> dsimp [scalarState, mindActivity, mindTrace]
    · norm_num
    · exact hw⟩

/-- These are the actual complete writer coefficients at the admitted
starts, not a held path or prescribed activity trajectory. -/
theorem scalar_opposite_writes (β ε w : ℝ) :
    assembledDrift (scalarMind β ε).drift (fun _ ↦ 0) (fun _ ↦ 0)
        (scalarState w) (.inl (0,0)) = -(1-β) * w^2 / 4 ∧
    assembledDrift (scalarMind β ε).drift (fun _ ↦ w/2) (fun _ ↦ 0)
        (scalarState w) (.inl (0,0)) = (1-β) * w^2 / 4 := by
  constructor <;>
    simp [assembledDrift, scalarMind, scalarState, scalarData, RationalMind.toInstance,
      EquationInstance.drift, mindRelation, mindActivity, mindTrace] <;> ring

/-- The acquired coordinate and entering activity/trace are shared by
both preparations. The chosen positive innovations are never removed. -/
theorem scalar_loading (β ε : ℝ) (z : InstanceArguments 1 1 Unit Unit) :
    (scalarMind β ε).amplitude z = baseMatrix ε := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp [scalarMind, scalarData, RationalMind.toInstance, baseMatrix] <;>
    split_ifs <;> norm_num

theorem scalar_loading_bound {ε : ℝ} (β : ℝ)
    (z : InstanceArguments 1 1 Unit Unit) (c : CoordinateIndex (Fin 1) 1 Unit Unit) :
    (∑ j, ((scalarMind β ε).amplitude z c j)^2) ≤ ε^2 := by
  rw [scalar_loading]
  rcases c with c | (c | (c | c)) <;>
    simp [baseMatrix, sq_nonneg]

variable {Ω : Type*} [MeasurableSpace Ω]

def scalarProgram (u : ℝ) (hu : 0 ≤ u) : InputProgram 1 where
  read := fun _ _ ↦ u
  measurable := measurable_const
  bound := u
  bound_nonneg := hu
  bounded := fun _ ↦ by simp [pi_norm_const, abs_of_nonneg hu]
  nonnegative := fun _ _ ↦ hu

def scalarExperiment {β ε w u : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (C : EpisodeCalendar) :
    StateExperiment Ω 1 1 Unit Unit (Fin 3) :=
  episodeExperiment (scalarMind β ε) (scalarMind_admitted hβ hβ1 hε) G hG
    (scalarProgram u hu) (fun _ i hi ↦ False.elim (hi (Finset.mem_univ i)))
    (scalarPreparation w hw) C (fun _ ↦ ε) (fun _ ↦ hε)
    (fun z _ c ↦ scalar_loading_bound β z c)

def scalarConstant (β ε : ℝ) : ConstantInstanceNoise (scalarMind β ε) :=
  ⟨baseMatrix ε, scalar_loading β ε⟩

variable {β ε w u : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
  (hw : 0 ≤ w) (hu : 0 ≤ u) (G : EquationGround Ω (Fin 3))
  (hG : CompletedEquationGround G) (C : EpisodeCalendar)

local notation "E" => scalarExperiment hβ hβ1 hε hw hu G hG C

theorem scalar_initial (ω : Ω) : ((E).supportHistory ω).state 0 = scalarState w := by
  rw [physicalGlobal_state_zero]
  rfl

theorem scalar_initial_pulse (ω : Ω) : ((E).supportHistory ω).pulse 0 = 0 := by
  classical
  let R := (E).supportHistory ω
  let S := R.native 0 true
  have hs : R.realPath 0 = scalarPreparation w hw :=
    Subtype.ext (scalar_initial hβ hβ1 hε hw hu G hG C ω)
  funext i
  change nativeFocusPulse S 0 i = 0
  apply ite_eq_right
  rintro ⟨k, t, hk, _, _⟩
  have hat := (S.search k).attained t i hk
  have ht0 : t = 0 := le_antisymm hat.2.1
    ((mul_nonneg (Nat.cast_nonneg k) S.positive_pause.le).trans
      (native_event_time_lower S k t i hk))
  have hq := hat.2.2
  change 0 ≤ R.reads.guards true (R.realPath t) i at hq
  rw [ht0, hs] at hq
  change 0 ≤ (scalarMind β ε).reads.guards true (scalarPreparation w hw) i at hq
  norm_num [PhysicalNativeReads.guards, scalarMind, scalarData, RationalMind.toInstance,
    scalarPreparation, scalarState, mindActivity] at hq

theorem scalar_initial_input (ω : Ω) (hω : (E).own.data.toPhysicalNoiseData.Good ω) :
    ((E).supportHistory ω).input 0 = fun _ ↦ u := by
  classical
  unfold PhysicalGlobalData.input
  rw [max_self, Real.toNNReal_zero]
  change (if (E).own.data.toPhysicalNoiseData.Good ω then (fun _ : Fin 1 ↦ u)
    else (0 : Fin 1 → ℝ)) = _
  rw [ite_eq_left hω]

theorem scalar_own_innovations : ∀ᵐ ω ∂G.μ, ∀ t ≤ C.boundary 4,
    (E).ownPath t ω (.inl (0,0)) = ε * G.brownian 0 t ω := by
  filter_upwards [(E).ownPath_constant (scalarConstant β ε)] with ω hω t ht
  rw [hω t ht]
  change loadedSum ((scalarConstant β ε).matrix (.inl (0,0))) G.brownian t ω = _
  simp [loadedSum, scalarConstant, baseMatrix]

theorem scalar_own_innovation_mean {s t : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ C.boundary 4) :
    G.μ[fun ω ↦ (E).ownPath t ω (.inl (0,0)) - (E).ownPath s ω (.inl (0,0)) |
      G.filtration s] =ᵐ[G.μ] 0 := by
  have he : (fun ω ↦ (E).ownPath t ω (.inl (0,0)) - (E).ownPath s ω (.inl (0,0)))
      =ᵐ[G.μ] fun ω ↦ ε * (G.brownian 0 t ω - G.brownian 0 s ω) := by
    filter_upwards [scalar_own_innovations hβ hβ1 hε hw hu G hG C] with ω hω
    rw [hω t ht, hω s (hst.trans ht)]
    ring
  exact (condExp_congr_ae he).trans (original_increment_conditional_mean G 0 ε hst)

/-- The native initial writer uses the same prepared state and has no
initial pulse. The sensory value is read from the constructed causal world. -/
theorem scalar_native_write : ∀ᵐ ω ∂G.μ,
    assembledDrift ((E).supportHistory ω).data
      (((E).supportHistory ω).input 0) (((E).supportHistory ω).pulse 0)
      (((E).supportHistory ω).state 0) (.inl (0,0)) =
        (1-β)*w*(u-w/4) + β*(1/4)*(w-w) := by
  filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hω
  rw [scalar_initial hβ hβ1 hε hw hu G hG C ω,
    scalar_initial_pulse hβ hβ1 hε hw hu G hG C ω,
    scalar_initial_input hβ hβ1 hε hw hu G hG C ω hω]
  change assembledDrift (canonicalPresenceData (scalarMind β ε).drift)
    (fun _ ↦ u) 0 (scalarState w) (.inl (0,0)) = _
  simp [assembledDrift, canonicalPresenceData, scalarMind, scalarState, scalarData,
    RationalMind.toInstance, EquationInstance.drift, mindRelation, mindActivity, mindTrace]
  ring_nf
  simp

theorem scalar_native_write_mean :
    G.μ[fun ω ↦ assembledDrift ((E).supportHistory ω).data
      (((E).supportHistory ω).input 0) (((E).supportHistory ω).pulse 0)
      (((E).supportHistory ω).state 0) (.inl (0,0)) | G.filtration 0] =ᵐ[G.μ]
        fun _ ↦ (1-β)*w*(u-w/4) + β*(1/4)*(w-w) := by
  let := G.probability
  exact (condExp_congr_ae (scalar_native_write hβ hβ1 hε hw hu G hG C)).trans
    (by rw [condExp_const (G.filtration.le 0)])

end
end MindFormal.A595Carried

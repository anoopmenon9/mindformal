import MindFormal.Chapters.Ch10.A595Paper.Noise
import MindFormal.Tools.A595Paper.Ports
import MindFormal.Run.A595Paper.History

set_option linter.style.header false

/-! The installed CR0 finite mind with one freely chosen positive constant amplitude.
A choice is shared by every program and horizon in the resulting family. Its alphabet
and local command table are fixed once. An initial paper changes only the
world's initial contents. The neural start and every coefficient, noise
amplitude, value rate, sensory strength, and command decoder stay fixed. -/
namespace MindFormal.A630PaperPrograms.NoiseChoice
open MindFormal.A595Paper
noncomputable section
open Set MeasureTheory
open Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ : Type*} [Fintype Γ]

def chosenParameters (n : ℕ) (σ : ℝ) (hσ : 0 < σ) : ComputationalParameters (n + 4) :=
  { fixedParameters n with σ := σ, σ_pos := hσ }

variable (σ : ℝ) (hσ : 0 < σ)

def paperMind (Γ : Type*) [Fintype Γ] (σ : ℝ) (hσ : 0 < σ) :=
  (chosenParameters (viewCount Γ) σ hσ).mind

def paperBackground (Γ : Type*) [Fintype Γ] : ℝ := 1 / (4 * (viewCount Γ + 4) + 1)

theorem paper_background_bounds : paperBackground Γ ∈ Icc (0 : ℝ) 1 := by
  unfold paperBackground
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    have h := Nat.cast_nonneg (α := ℝ) (viewCount Γ)
    linarith

theorem paper_observation_code (s : Tape Γ) :
    observation portPattern (paperBackground Γ) s =
      sensoryCode (viewCount Γ) {viewPort s.view} := by
  funext i
  simp only [observation, portPattern_eq, sensoryCode, Finset.mem_singleton]
  split_ifs
  · rfl
  · simp only [paperBackground, sensoryGain, Nat.cast_add, Nat.cast_ofNat]

variable {Ω : Type*} [MeasurableSpace Ω]

def paperWorld (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ) :
    ConstructedWorld (paperMind Γ σ hσ) ground :=
  world (paperMind Γ σ hσ) ground rfl initial (portCommand start table) portPattern
    (paperBackground Γ) paper_background_bounds

def paperExperiment (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ) :
    StateExperiment Ω (viewCount Γ + 4) 2 Unit Unit (PageFamily.Coord (viewCount Γ + 4)) where
  mind := paperMind Γ σ hσ
  admission := computational_admission (chosenParameters (viewCount Γ) σ hσ)
  ground := ground
  completed := complete
  world := paperWorld σ hσ ground initial start table
  start := ⟨fun _ ↦ preparedStart (viewCount Γ) v, measurable_const⟩
  start_sq := by let := ground.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ (chosenParameters (viewCount Γ) σ hσ).σ
  bound_pos := fun _ ↦ (chosenParameters (viewCount Γ) σ hσ).σ_pos
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      simp [paperMind, ComputationalParameters.mind, PageFamily.mind, PageFamily.matrix,
        ComputationalParameters.base, chosenParameters, sq_nonneg]

variable (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ + 4) → PageFamily.Values)
  (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)

theorem paper_data (ω : Ω) :
    ((paperExperiment σ hσ ground complete H v initial start table).supportHistory ω).data =
      (chosenParameters (viewCount Γ) σ hσ).mind.drift := rfl

theorem paper_start (ω : Ω) :
    ((paperExperiment σ hσ ground complete H v initial start table).supportHistory ω).start =
      preparedStart (viewCount Γ) v := rfl

theorem paper_ready (ω : Ω) :
    Ready (viewCount Γ)
      ((paperExperiment σ hσ ground complete H v initial start table).supportHistory ω) 0 := by
  let G := (paperExperiment σ hσ ground complete H v initial start table).supportHistory ω
  have he : G.state 0 = (preparedStart (viewCount Γ) v).val := physicalGlobal_state_zero G
  have hb := prepared_all_fields (viewCount Γ) v
  change Ready (viewCount Γ) G 0
  constructor
  · intro i
    simpa only [PhysicalGlobalData.x, he] using (hb.1 i).1
  · intro i
    simpa only [PhysicalGlobalData.x, he] using (hb.1 i).2
  · intro i
    simpa only [PhysicalGlobalData.r, he] using (hb.2.1 i ()).2
  · intro i j
    simpa only [PhysicalGlobalData.W, he] using hb.2.2.1 i j

theorem paper_initial_act (ω : Ω) :
    ((((paperExperiment σ hσ ground complete H v initial start table).supportHistory ω).native
      H false).search 0).event = some (0, 0) :=
  prepared_initial_act (viewCount Γ) v _ rfl rfl H false

theorem paper_read (ω : Ω)
    (hg : let E := paperExperiment σ hσ ground complete H v initial start table
      E.own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (h : FiniteActionHistory (Fin (viewCount Γ + 4))) :
    ((paperExperiment σ hσ ground complete H v initial start table).supportHistory ω).read t h =
      observation portPattern (paperBackground Γ)
        (historyState initial (portCommand start table) h) := by
  change (if _ then _ else _) = _
  rw [ite_eq_left hg]
  rfl

theorem paper_input_code (ω : Ω)
    (hg : let E := paperExperiment σ hσ ground complete H v initial start table
      E.own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    ∃ correct : Fin (viewCount Γ + 4),
      ((paperExperiment σ hσ ground complete H v initial start table).supportHistory ω).input t =
        sensoryCode (viewCount Γ) {correct} := by
  rw [input_native_history _ H t ht, paper_read σ hσ ground complete H v initial start table ω hg,
    paper_observation_code]
  exact ⟨_, rfl⟩

end
end MindFormal.A630PaperPrograms.NoiseChoice

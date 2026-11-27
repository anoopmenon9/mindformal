import MindFormal.Chapters.Ch11.A799PaperRepertoire.Bill
import MindFormal.Chapters.Ch11.A799PaperRepertoire.Focus
import MindFormal.Chapters.Ch11.A630PaperPrograms.NoiseSimulation

set_option linter.style.header false

/-! The repeatable CR0 block certificate on one continuing run of the
installed member at amplitude `σ`, for any finite alphabet, local table,
start command and initial paper. Each block re-enters the whole-state
envelope, its V act is the table's command at the next carried release,
the recognition content alone is aware at its end, and IV's own race
focuses it in the block's second half. The certificate is the finite family
of original-driver excursion complements; no command stream, enclosure,
focus event or reset is an input. -/
namespace MindFormal.A799PaperRepertoire
noncomputable section
open Set MeasureTheory Logic.L82.Paper A595Paper A630PaperPrograms
open scoped NNReal

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
variable (σ : ℝ) (hσ : 0 < σ)

/-- Everything the block certificate gives on one path. -/
def BlockRecord (G : PhysicalGlobalData (viewCount Γ + 4) 2 Unit Unit) (H : ℝ≥0)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ) (count : ℕ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) H, ∃ c, G.input t = sensoryCode (viewCount Γ) {c}) ∧
  (∀ k ≤ count, Ready (viewCount Γ) G k) ∧
  (∀ k ≤ count, ((G.native H false).search k).event =
    some ((k : ℝ), controlledLabel initial start table k)) ∧
  (∀ k ≤ count, historyState initial (portCommand start table)
    (nativePrefixHistory (G.native H false) (k + 1)) = controlledTape initial start table k) ∧
  (∀ k < count, ReportRead G ((k : ℝ) + 1)
    (viewPort (controlledTape initial start table k).view)) ∧
  (∀ k < count, ∃ j t, t ∈ Icc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) ∧
    ((G.native H true).search j).event =
      some (t, viewPort (controlledTape initial start table k).view))

theorem native_blocks
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) (ω : Ω)
    (hg : (NoiseChoice.paperExperiment σ hσ ground complete H v initial start
      table).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ k < count, ω ∉
      (NoiseChoice.paperExperiment σ hσ ground complete H v initial start
        table).ownExcursion ordinaryCoordinate
        (ordinaryAllowance (preparedRowRadius (viewCount Γ)))
        (fun _ ↦ (k : ℝ≥0)) 1) :
    BlockRecord ((NoiseChoice.paperExperiment σ hσ ground complete H v initial start
      table).supportHistory ω) H initial start table count := by
  let E := NoiseChoice.paperExperiment σ hσ ground complete H v initial start table
  let G := E.supportHistory ω
  let label := controlledLabel initial start table
  have hHr : (count : ℝ) + 1 ≤ H := by exact_mod_cast hH
  have hpause : G.pause false = 1 := rfl
  have hpaper (k : ℕ)
      (he : ∀ j ≤ k, ((G.native H false).search j).event = some ((j : ℝ), label j)) :
      historyState initial (portCommand start table)
        (nativePrefixHistory (G.native H false) (k + 1)) =
          controlledTape initial start table k := by
    rw [historyState_prefix (G.native H false) (k + 1)
      (fun j ↦ label j.val) (fun j ↦ (j.val : ℝ))
      (fun j ↦ he j.val (by have := j.isLt; omega)) initial (portCommand start table)]
    exact controlled_prefix initial start table k
  have hw (k : ℕ) (hk : k < count) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (k : ℝ) + s ∈ Icc 0 (H : ℝ) := by
    have hkr : (k : ℝ) + 1 ≤ count := by exact_mod_cast hk
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k, hs.1, hs.2]
  have hall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      ∃ c, G.input t = sensoryCode (viewCount Γ) {c} :=
    NoiseChoice.paper_input_code σ hσ ground complete H v initial start table ω hg t ht
  have hcode (k : ℕ) (hk : k < count) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ foreground : Finset (Fin (viewCount Γ + 4)),
        1 ≤ foreground.card ∧ foreground.card ≤ 2 ∧
          G.input ((k : ℝ) + s) = sensoryCode (viewCount Γ) foreground := by
    obtain ⟨correct, hc⟩ := hall ((k : ℝ) + s) (hw k hk s hs)
    exact ⟨{correct}, by simp, by simp, hc⟩
  have hinput (k : ℕ) (hk : k < count)
      (he : ∀ j ≤ k, ((G.native H false).search j).event = some ((j : ℝ), label j))
      (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      G.input ((k : ℝ) + s) = sensoryCode (viewCount Γ)
        {viewPort (controlledTape initial start table k).view} := by
    rw [input_after_act G H k k ((k : ℝ) + s) (label k) (hw k hk s ⟨hs.1.le, hs.2⟩)
      (he k le_rfl) (by linarith [hs.1]) (by rw [hpause]; linarith [hs.2])]
    rw [NoiseChoice.paper_read σ hσ ground complete H v initial start table ω hg,
      hpaper k he, NoiseChoice.paper_observation_code]
  have hquiet (k : ℕ) (hk : k < count) : Quiet (viewCount Γ) G k :=
    quiet_of_no_excursion (viewCount Γ) E (fun _ ↦ (k : ℝ≥0)) ω hg (hnoise k hk)
  have aux : ∀ k ≤ count,
      Ready (viewCount Γ) G k ∧
      (∀ j ≤ k, ((G.native H false).search j).event = some ((j : ℝ), label j)) ∧
      ∀ j < k, ReportRead G ((j : ℝ) + 1)
        (viewPort (controlledTape initial start table j).view) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Nat.cast_zero] using
          NoiseChoice.paper_ready σ hσ ground complete H v initial start table ω
      · intro j hj
        have hj0 : j = 0 := by omega
        subst j
        simpa only [Nat.cast_zero, label, controlledLabel] using
          NoiseChoice.paper_initial_act σ hσ ground complete H v initial start table ω
      · intro j hj
        omega
    | succ k ih =>
      intro hk
      have hkc : k < count := by omega
      obtain ⟨entry, he, aware⟩ := ih (by omega)
      have hkr : (k : ℝ) + 1 ≤ count := by exact_mod_cast hk
      have step := ordinary_operation (viewCount Γ) G rfl rfl rfl (Nat.cast_nonneg k)
        entry (hquiet k hkc) (hcode k hkc) (viewPort (controlledTape initial start table k).view)
        (hinput k hkc he) H (by linarith) k (label k) (he k le_rfl)
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Nat.cast_add, Nat.cast_one] using step.1
      · intro j hj
        by_cases hle : j ≤ k
        · exact he j hle
        · have hjk : j = k + 1 := by omega
          subst j
          simpa only [Nat.cast_add, Nat.cast_one, label, controlledLabel] using step.2.1
      · intro j hj
        by_cases hlt : j < k
        · exact aware j hlt
        · have hjk : j = k := by omega
          subst j
          exact step.2.2
  obtain ⟨_, he, aware⟩ := aux count le_rfl
  refine ⟨hall, fun k hk ↦ (aux k hk).1, he,
    fun k hk ↦ hpaper k (fun j hj ↦ he j (hj.trans hk)), aware, ?_⟩
  intro k hk
  have hkr : (k : ℝ) + 1 ≤ count := by exact_mod_cast hk
  have hek (j : ℕ) (hj : j ≤ k) := he j (hj.trans hk.le)
  exact focus_in_block (viewCount Γ) G rfl rfl rfl (Nat.cast_nonneg k) (aux k hk.le).1
    (hquiet k hk) (hcode k hk) _ (hinput k hk hek) H (by linarith)

/-- The block certificate's event: one fixed amplitude, one measurable
event of mass at least `(1 - p_o)^count`, constructed from the original
Brownian ground before any table, paper or count is used by the mind. -/
theorem native_event
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) :
    ∃ good : Set Ω, MeasurableSet good ∧
      (1 - blockPrice (viewCount Γ + 4) (preparedRowRadius (viewCount Γ)) σ) ^ count ≤
        ground.μ.real good ∧
      ∀ ω ∈ good,
        (NoiseChoice.paperExperiment σ hσ ground complete H v initial start
          table).own.data.toPhysicalNoiseData.Good ω ∧
        BlockRecord ((NoiseChoice.paperExperiment σ hσ ground complete H v initial start
          table).supportHistory ω) H initial start table count := by
  let E := NoiseChoice.paperExperiment σ hσ ground complete H v initial start table
  obtain ⟨good, hm, hp, hg⟩ := prefix_noise σ hσ (viewCount Γ) E rfl count hH
  exact ⟨good, hm, hp, fun ω hω ↦ ⟨(hg ω hω).1,
    native_blocks σ hσ ground complete H v initial start table count hH ω (hg ω hω).1
      (hg ω hω).2⟩⟩

end
end MindFormal.A799PaperRepertoire

import MindFormal.Chapters.Ch16.A695LogicPaper.DrawRows
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawOrdinary
import MindFormal.Tools.A695LogicPaper.DrawPorts
import MindFormal.Chapters.Ch10.A595Paper.Family

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ : Type*} [Fintype Γ]

def drawForeground (draw v : View Γ) : Finset (Fin (viewCount Γ+4)) :=
  if v=draw then {1,2} else {viewPort v}

theorem draw_foreground_card (draw v : View Γ) :
    1 ≤ (drawForeground draw v).card ∧ (drawForeground draw v).card ≤ 2 := by
  have h12 : (1 : Fin (viewCount Γ+4)) ≠ 2 := by
    intro h
    have he := congrArg Fin.val h
    norm_num [Nat.mod_eq_of_lt (by omega : 1<viewCount Γ+4),
      Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4)] at he
  unfold drawForeground
  split_ifs <;> simp [h12]

theorem draw_observation_code (draw : View Γ) (s : Tape Γ) :
    observation (drawPattern draw) (paperBackground Γ) s =
      sensoryCode (viewCount Γ) (drawForeground draw s.view) := by
  funext i
  simp only [observation,drawPattern_eq,drawForeground,sensoryCode]
  by_cases h : s.view=draw
  · simp only [h,ite_true,Finset.mem_insert,Finset.mem_singleton]
    split_ifs
    · rfl
    · simp only [paperBackground,sensoryGain,Nat.cast_add,Nat.cast_ofNat]
  · simp only [h,ite_false,Finset.mem_singleton]
    split_ifs
    · rfl
    · simp only [paperBackground,sensoryGain,Nat.cast_add,Nat.cast_ofNat]

variable {Ω : Type*} [MeasurableSpace Ω]

def drawWorld (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
    (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
    (start : Command Γ) (table : View Γ → Command Γ) :
    ConstructedWorld (drawMind P σs) ground :=
  world (drawMind P σs) ground rfl initial (drawDecode bit start table)
    (drawPattern draw) (paperBackground Γ) paper_background_bounds

/-- A single fixed mind and literal finite decoder, for every initial paper.
The world only folds received commands and senses their resulting local view. -/
def drawExperiment (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
    (hs : P.parameters.σ ≤ σs)
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ+4) → PageFamily.Values)
    (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
    (start : Command Γ) (table : View Γ → Command Γ) :
    StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)) where
  mind := drawMind P σs
  admission := mind_admitted P hs
  ground := ground
  completed := complete
  world := drawWorld P σs ground initial draw bit start table
  start := ⟨fun _ ↦ preparedStart (viewCount Γ) v,measurable_const⟩
  start_sq := by let := ground.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ σs
  bound_pos := fun _ ↦ P.parameters.σ_pos.trans_le hs
  amp_bound := by
    intro c z _ _ _
    have hsp := P.parameters.σ_pos.trans_le hs
    rcases c with ij | (i | (ib | il))
    · change ∑ j,(drawMatrix (viewCount Γ) P.parameters.σ σs z.2.1 (.inl ij) j)^2 ≤ _
      rw [relation_row_sq]
      exact sq_le_sq₀ P.parameters.σ_pos.le hsp.le |>.mpr hs
    · rw [show (∑ j,((drawMind P σs).amplitude z (.inr (.inl i)) j)^2)=
        (drawScale (viewCount Γ) P.parameters.σ σs z.2.1 (.inr (.inl i)))^2 from
          activity_row_sq (viewCount Γ) P.parameters.σ σs z.2.1 i]
      exact sq_le_sq₀ (scale_bounds _ P.parameters.σ_pos hs _ _).1.le hsp.le |>.mpr
        (scale_bounds _ P.parameters.σ_pos hs _ _).2
    · simpa [drawMind,drawMatrix,drawScale] using
        (sq_le_sq₀ P.parameters.σ_pos.le hsp.le |>.mpr hs)
    · simp [drawMind,drawMatrix,sq_nonneg]

variable (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

local notation "E" => drawExperiment P σs hs ground complete H v initial draw bit start table

theorem draw_initial_entry (ω : Ω) :
    Entry (viewCount Γ) P
      ((E).supportHistory ω)
      0 := by
  let G :=
    (E).supportHistory ω
  have he : G.state 0=(preparedStart (viewCount Γ) v).val := physicalGlobal_state_zero G
  have hb := prepared_all_fields (viewCount Γ) v
  change Entry (viewCount Γ) P G 0
  constructor
  · intro i
    simpa only [PhysicalGlobalData.x,he] using (hb.1 i).1
  · intro i
    simpa only [PhysicalGlobalData.x,he] using (hb.1 i).2
  · intro i
    simpa only [PhysicalGlobalData.r,he] using (hb.2.1 i ()).2
  · intro i j
    change |G.state 0 (.inl (i,j))| ≤ P.K
    rw [he]
    simpa only [preparedStart,abs_zero] using P.K_pos.le

theorem draw_read (ω : Ω)
    (hg : (E).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (h : FiniteActionHistory (Fin (viewCount Γ+4))) :
    ((E).supportHistory ω).read t h =
      observation (drawPattern draw) (paperBackground Γ)
        (historyState initial (drawDecode bit start table) h) := by
  change (if _ then _ else _)=_
  rw [ite_eq_left hg]
  rfl

theorem draw_input_code (ω : Ω)
    (hg : (E).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    ∃ fg : Finset (Fin (viewCount Γ+4)),1 ≤ fg.card ∧ fg.card ≤ 2 ∧
      ((E).supportHistory ω).input t =
        sensoryCode (viewCount Γ) fg := by
  rw [input_native_history _ H t ht,
    draw_read P σs hs ground complete H v initial draw bit start table ω hg,
    draw_observation_code]
  exact ⟨_,(draw_foreground_card _ _).1,(draw_foreground_card _ _).2,rfl⟩

end
end MindFormal.A695LogicPaper.PrivatePaper

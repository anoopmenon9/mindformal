import MindFormal.Example.A652Semantic.LiveNoise
import MindFormal.Example.A652Semantic.PathTransfer
import MindFormal.Run.A652Semantic.ExperimentData

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def inputCap (A : BankChoice) : ℝ := max A.C.D.U readSigma
def logicBar (A : BankChoice) : ℝ := readBar (amplitude A.C.P A.C.D.U)
def comparisonError (A : BankChoice) (ε : ℝ) : ℝ :=
  2*(transferF A.C.P (inputCap A) 5*ε*trialHorizon A.C)*
    Real.exp (2*transferL A.C.P (inputCap A) 5*trialHorizon A.C)

theorem inputCap_nonneg (A : BankChoice) : 0 ≤ inputCap A :=
  A.C.D.U_pos.le.trans (le_max_left _ _)

theorem logicBar_pos (A : BankChoice) : 0 < logicBar A := by
  dsimp [logicBar,readBar,readSigma]
  linarith [A.amplitude_lower]

/-- A single finite positive perturbation works for all 85 word programs. -/
theorem choose_live_parameter (A : BankChoice) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 2*ε < logicBar A/8 ∧
      comparisonError A ε < 1 ∧ comparisonError A ε < logicBar A/8 := by
  obtain ⟨ε,he,he1,hebar,herr⟩ := finite_live_choice
    (d:=min 1 (logicBar A/8))
    (trialHorizon A.C).coe_nonneg (transferL_nonneg A.C.P (inputCap A) 5)
    (transferF_nonneg A.C.P (inputCap_nonneg A) (by norm_num : (0:ℝ) ≤ 5))
    (lt_min (by norm_num : (0:ℝ) < 1) (div_pos (logicBar_pos A) (by norm_num)))
  exact ⟨ε,he,he1,hebar.trans_le (min_le_right _ _),
    herr.trans_le (min_le_left _ _),herr.trans_le (min_le_right _ _)⟩

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1000001
      (pairedGenerator.markLaw 1000001 (by norm_num) paired_rate_cap))

set_option maxHeartbeats 800000 in
-- Reducing the complete solver records exposes the full moving native coefficients.
/-- The source/solver reduction and the analytic path comparison are
checked separately from the measurable event construction. -/
theorem transferred_paths (A : BankChoice) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (he1 : comparisonError A ε < 1) (w : Word) (ω : Ω)
    (he : (wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).own.data.toPhysicalNoiseData.Good ω)
    (hr : (neutralExperiment B hB clock A w).own.data.toPhysicalNoiseData.Good ω)
    (hbox : ∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),
      ‖coreState (((neutralExperiment B hB clock A w).supportHistory ω).state t)‖ ≤ 4)
    (hpulse : ∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),
      ((neutralExperiment B hB clock A w).supportHistory ω).pulse t=0)
    (hw : ∀ t : ℝ≥0,t ≤ trialHorizon A.C →
      coreState (((wordExperiment B hB clock A ε (logicBar A) hε hε1
        (logicBar_pos A) w).supportHistory ω).driver t)=
      coreState (((neutralExperiment B hB clock A w).supportHistory ω).driver t)) :
    let G := (wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω
    let Q := (neutralExperiment B hB clock A w).supportHistory ω
    ∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),
      ‖coreState (G.state t)-coreState (Q.state t)‖ ≤ comparisonError A ε ∧
      ‖coreState (G.state t)-coreState (Q.state t)‖ < 1 := by
  intro G Q
  have hdG : G.data=liveData A.C.P ε (logicBar A) hε (logicBar_pos A) :=
    history_data (wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w) ω
  have hdQ : Q.data=neutralData A.C.P :=
    history_data (neutralExperiment B hB clock A w) ω
  have hstart : coreState G.start.val=coreState Q.start.val := by
    rw [history_start,history_start]
    rfl
  apply live_path_transfer A.C.P ε (logicBar A) hε hε1 (logicBar_pos A)
    (trialHorizon A.C) (inputCap A) (inputCap_nonneg A) G Q hdG hdQ hstart
    (fun t ↦ hw ⟨t,t.property.1⟩ (by exact_mod_cast t.property.2)) ?_ ?_ hpulse hbox he1
  · intro t ht
    rw [neutral_input B hB clock A w ω hr ht.1]
    have hh := word_input_bounds B clock A w ω t
    exact ⟨hh.2,hh.1⟩
  · intro t ht i
    have hh := live_input_bounds B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w ω he ht.1 i
    rw [neutral_input B hB clock A w ω hr ht.1]
    exact hh

/-- Terminal semantics is a finite numerical estimate; it does not
reduce or compare any solver record. -/
theorem terminal_logic (A : BankChoice) (w : Word) (x y z : Fin 4 → ℝ)
    {error : ℝ} (he : error < logicBar A/8)
    (hd : ∀ i,|x i-y i| ≤ error)
    (hfix : A617Judgment.VectorQuery.field readSigma readOffset A.C.G
      (display (wordSet w)) z=z)
    (hz : ∀ i,0 ≤ z i ∧ z i ≤ 1-readOffset)
    (hread : ∀ i,|y i-z i| ≤ readError A.C) :
    ∀ p : Port,logicBar A ≤ x (portCode p) ↔ entails {q | q ∈ w.list} p := by
  have herr (i : Fin 4) : |x i-z i| < logicBar A/4 := by
    have ht := abs_sub_le (x i) (y i) (z i)
    have hm : readError A.C < logicBar A/8 := A.read_margin
    linarith [hread i,hd i]
  have hl := pair_read_robust_ge (wordSet w) (wordSet_card w)
    (amplitude A.C.P A.C.D.U) A.amplitude_lower A.amplitude_upper A.C.G
    A.row_nonnegative A.row_bound A.bank_gap z hfix hz x herr
  intro p
  exact (hl (portCode p)).trans (word_represented w p)

-- Solver-record reduction is confined to this construction lemma.
set_option maxHeartbeats 800000 in
-- Reducing the complete solver records exposes the full moving native coefficients.
/-- The actual live run retains moving gain, both value coordinates,
native modes and strict-past returns. The neutral event and an almost-sure
original-noise identity imply its whole-horizon closure and logical read. -/
theorem live_event (A : BankChoice) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (he1 : comparisonError A ε < 1)
    (hebar : comparisonError A ε < logicBar A/8) (w : Word) :
    let E := wordExperiment B hB clock A ε (logicBar A) hε hε1 (logicBar_pos A) w
    let R := neutralExperiment B hB clock A w
    ∃ S : Set Ω, MeasurableSet S ∧ 1-A.C.price 1000001 ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧
        R.own.data.toPhysicalNoiseData.Good ω ∧
        A617Judgment.Episodes.Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0:ℝ) A.C.T,∀ i j,
          |mindRelation ((R.supportHistory ω).state t) i j| < A.C.D.Kw) ∧
        (∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),∀ i,
          |(R.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ A.C.D.bx+A.C.J.bq) ∧
        (∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),∀ i,
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ A.C.D.bx+A.C.J.bq) ∧
        (∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),
          ‖coreState ((E.supportHistory ω).state t)‖ ≤ 5) ∧
        (∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),
          ‖coreState ((E.supportHistory ω).state t)-
            coreState ((R.supportHistory ω).state t)‖ ≤ comparisonError A ε) ∧
        (∀ p : Port,logicBar A ≤ mindActivity
          ((E.supportHistory ω).state (trialHorizon A.C)) (portCode p) ↔
          entails {q | q ∈ w.list} p) := by
  intro E R
  let := B.probability
  obtain ⟨S,hS,hp,hpoint⟩ := neutral_event B hB clock A w
  have hnoise := core_driver_ae A.C.P ε (logicBar A) hε hε1 (logicBar_pos A)
    B hB (trialHorizon A.C) (neutralWorld B clock A w)
  obtain ⟨V,hV,hVm,hVpoint⟩ := A617Judgment.event_restrict_ae B.μ
    (fun s hs ↦ B.filtration.le 0 _ (hB s hs)) S hS _ hnoise
  refine ⟨V,hV,by rw [hVm]; exact hp,?_⟩
  intro ω hω
  obtain ⟨hs,he,hr,hw⟩ := hVpoint ω hω
  obtain ⟨_,hc,htrain,hraw,hbox,hpulse,z,hfix,hz,hread⟩ := hpoint ω hs
  let G := E.supportHistory ω
  let Q := R.supportHistory ω
  have hbound := transferred_paths B hB clock A ε hε hε1 he1 w ω he hr hbox hpulse hw
  refine ⟨he,hr,hc,htrain,hraw,?_,?_,fun t ht ↦ (hbound t ht).1,?_⟩
  · intro t ht i
    have hd := congrFun (hw t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2))
      (.inr (.inl i))
    change G.driver t.toNNReal (.inr (.inl i))=Q.driver t.toNNReal (.inr (.inl i)) at hd
    rw [hd]
    exact hraw t ht i
  · intro t ht
    have hn := norm_le_norm_sub_add (coreState (G.state t)) (coreState (Q.state t))
    linarith [(hbound t ht).2,hbox t ht]
  · apply terminal_logic A w (mindActivity (G.state (trialHorizon A.C)))
      (mindActivity (Q.state (trialHorizon A.C))) z hebar ?_ hfix hz hread
    intro i
    exact (norm_le_pi_norm
      (coreState (G.state (trialHorizon A.C))-coreState (Q.state (trialHorizon A.C)))
      (.inr (.inl i))).trans
      (hbound (trialHorizon A.C) ⟨(trialHorizon A.C).coe_nonneg,le_rfl⟩).1

end
end MindFormal.A652Semantic

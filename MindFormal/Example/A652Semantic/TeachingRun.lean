import MindFormal.Example.A652Semantic.LiveTransfer
import MindFormal.Tools.A652Semantic.Teaching
import MindFormal.Example.TaskPreparations.ReturnSemantics
import MindFormal.Run.A595Paper.History

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem teaching_time_small (A : BankChoice) :
    teachingTime A.C.P.activity.ν < 1/2 ∧
      teachingTime A.C.P.activity.ν+1/24 < A.C.T := by
  have hl : Real.log (2:ℝ) ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have ht : teachingTime A.C.P.activity.ν < 1/2 := by
    apply (div_lt_iff₀ A.C.P.activity.ν_pos).mpr
    linarith [A.fast]
  exact ⟨ht,by linarith [A.training_duration]⟩

theorem logic_bar_small (A : BankChoice) : logicBar A < 1/1000000 := by
  have h := A.amplitude_upper
  dsimp [logicBar,readBar,readSigma]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1000001
      (pairedGenerator.markLaw 1000001 (by norm_num) paired_rate_cap))

/-- The teaching pulse itself forces qualification. Neither a teaching
winner nor a native event is an input to this lemma. -/
theorem teaching_qualification (A : BankChoice) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hebar : comparisonError A ε < logicBar A/8) (w : Word) (ω : Ω)
    (hg : (neutralExperiment B hB clock A w).own.data.toPhysicalNoiseData.Good ω)
    (hs : Clock.Simple (clock.sample ω))
    (hW : ∀ t ∈ Icc (0:ℝ) A.C.T,∀ i j,
      |mindRelation (((neutralExperiment B hB clock A w).supportHistory ω).state t) i j| <
        A.C.D.Kw)
    (hb : ∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),∀ i,
      |((neutralExperiment B hB clock A w).supportHistory ω).driver t.toNNReal
        (.inr (.inl i))| ≤ A.C.D.bx+A.C.J.bq)
    (hd : ∀ t ∈ Icc (0:ℝ) (trialHorizon A.C),
      ‖coreState (((wordExperiment B hB clock A ε (logicBar A) hε hε1
        (logicBar_pos A) w).supportHistory ω).state t)-
        coreState (((neutralExperiment B hB clock A w).supportHistory ω).state t)‖ ≤
          comparisonError A ε) :
    ∃ i, (1/32:ℝ) < mindActivity
      (((wordExperiment B hB clock A ε (logicBar A) hε hε1 (logicBar_pos A) w).supportHistory
        ω).state (teachingTime A.C.P.activity.ν)) i := by
  let C := A.C
  let W := neutralWorld B clock A w
  let Q := (neutralExperiment B hB clock A w).supportHistory ω
  let G := (wordExperiment B hB clock A ε (logicBar A) hε hε1
    (logicBar_pos A) w).supportHistory ω
  let t := teachingTime C.P.activity.ν
  let b := C.D.bx+C.J.bq
  let world := Clock.world (clock.sample ω) (episodeCap C) 0
  have ht0 : 0 ≤ t := (teachingTime_pos C.P.activity.ν_pos).le
  have htT : t ≤ C.T := by linarith [(teaching_time_small A).2]
  have htH : t ≤ trialHorizon C := by
    have hTH : C.T ≤ trialHorizon C :=
      (le_add_of_nonneg_right C.J.Lq.coe_nonneg).trans
        (le_add_of_nonneg_right C.J.H.coe_nonneg)
    exact htT.trans (by exact_mod_cast hTH)
  have hT (s : ℝ) (hs : s ∈ Icc 0 t) : s ≤ C.T := hs.2.trans htT
  have hm (i : Fin 4) : MeasurableSet {s | world s=i} :=
    (measurableSet_singleton i).preimage
      (Clock.world_measurable (clock.sample ω) (episodeCap C) 0)
  have hraw : 0 ≤ b := add_nonneg C.D.bx_pos.le C.J.bq_pos.le
  have hbs : b < 1/1000000 := by
    have hh := A.raw_budget
    dsimp [readOffset,readSigma] at hh
    change 16*b < _ at hh
    linarith
  have hX : 1-C.P.activity.g+2*b ≤ (3/2:ℝ) := by
    linarith [C.P.activity.g_pos]
  have hν : 1000000000000000000000000 < C.P.activity.ν := A.fast
  have hu : C.D.U=C.P.activity.ν := A.amplitudes
  have hσ : C.P.activity.σ=readSigma := A.sigma
  have hgeom : 90/(C.P.activity.σ+C.D.U-18)+2*b < 1/1000 := by
    have hden : 0 < C.P.activity.σ+C.D.U-18 := by rw [hu,hσ]; norm_num [readSigma]; linarith
    have hh : 90/(C.P.activity.σ+C.D.U-18) < 1/10000 := by
      apply (div_lt_iff₀ hden).mpr
      rw [hu,hσ]
      norm_num only [readSigma]
      linarith
    linarith
  have he := baseline_errors C.P B hB (trialHorizon C) W ω C.D.U_pos
    (show (0:ℝ) ≤ 3 by norm_num) (show (0:ℝ) ≤ 3/2 by norm_num) hraw hX
    (by norm_num : (3/2:ℝ) < 2)
    (by rw [hu]; norm_num; linarith : (4:ℝ)*3*(3/2) < C.D.U)
    C.D.amplitude_pos world hm (by
      intro s hs0
      calc
        Q.input s=wordInput B 1000001 _ clock C.D.U (episodeCap C) C.T 0 w ω s :=
          neutral_input B hB clock A w ω hg hs0.1
        _=Pi.single (world s) C.D.U := by
          simp only [wordInput,ite_eq_left (hT s hs0)]
          unfold trainInput portSignal
          dsimp only
          simp only [Clock.stoppedWorld_eq_world (episodeCap C) C.T 0
            (clock.sample ω) hs (hT s hs0)]
          funext i
          by_cases hi : world s=i
          · subst i; simp [world]
          · simp [world] at hi
            simp [world,hi,Ne.symm hi])
    (fun s hs0 i j ↦ by
      have hh := hW s ⟨hs0.1,hT s hs0⟩ i j
      have hk : C.D.Kw=3 := A.training_relation
      rw [hk] at hh
      exact hh.le)
    (fun s hs0 i ↦ hb s ⟨hs0.1,hs0.2.trans htH⟩ i)
  obtain ⟨i,hi⟩ := teaching_coordinate C.P.activity.ν_pos (amplitude C.P C.D.U) world hm
  have he0 := (he t ⟨ht0,le_rfl⟩ i).1
  norm_num only [Nat.cast_ofNat] at he0
  have hnear : |mindActivity (G.state t) i-mindActivity (Q.state t) i| ≤
      comparisonError A ε := by
    exact (norm_le_pi_norm (coreState (G.state t)-coreState (Q.state t))
      (.inr (.inl i))).trans (hd t ⟨ht0,htH⟩)
  have hA : (3/8:ℝ) ≤ amplitude C.P C.D.U := A.amplitude_lower
  have hbar : logicBar A < 1/1000000 := logic_bar_small A
  refine ⟨i,?_⟩
  change (1/32:ℝ) < mindActivity (G.state t) i
  change |mindActivity (Q.state t) i-baselineX C.P.activity.ν
    (amplitude C.P C.D.U) world i t| ≤ 90/(C.P.activity.σ+C.D.U-18)+2*b at he0
  have hl0 := (abs_le.mp he0).1
  have hl1 := (abs_le.mp hnear).1
  linarith

end
end MindFormal.A652Semantic

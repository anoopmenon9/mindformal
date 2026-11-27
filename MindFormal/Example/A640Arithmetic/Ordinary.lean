import MindFormal.Example.TaskPreparations.CheckingRun
import MindFormal.Example.TaskPreparations.NativeActs

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

def ordinaryData (strength bar : ℚ) :=
  data 6 (checkingLinks strength) 0 checkingStart checkingTrace tinyQ (2*tinyQ)
    bar 20 (fun i ↦ i == 3 || i == 4)

theorem ordinary_admissible (strength bar : ℚ) : (ordinaryData strength bar).Admissible := by
  apply data_admissible <;> norm_num [tinyQ]

/-- The arithmetic family changes only the specified strength, cue
allocation and commitment bar. All full native writers, reads, original
positive innovations, and actual-act primary returns are inherited. -/
def ordinaryExperiment (strength bar : ℚ) (χ : ℝ) (hχ : χ ∈ Icc (0:ℝ) (1/7))
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    StateExperiment Ω 8 2 Unit Unit (Coord 8) :=
  experiment (ordinaryData strength bar) (ordinary_admissible strength bar)
    (table_loading _ _ _ _ _ _ _ _ _)
    (by intro i; fin_cases i <;> norm_num [ordinaryData,data,checkingStart])
    (by intro i; fin_cases i <;> norm_num [ordinaryData,data,checkingTrace])
    G hG 10 (world (mind (ordinaryData strength bar) (ordinary_admissible strength bar)) rfl G
      (checkingReceived χ) (checking_received_nonnegative hχ) 10 checkingCode checking_code)

theorem ordinary_world_eq (strength bar : ℚ) (χ : ℝ) (hχ : χ ∈ Icc (0:ℝ) (1/7))
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)
    (ω : Ω) (h : FiniteActionHistory (Fin 8)) (t : ℝ) :
    strictPastInput (ordinaryExperiment strength bar χ hχ G hG).world.world t h ω=
      returned 6 (checkingReceived χ) 10 checkingCode t (actionPast t h) := rfl

def ordinaryBox (strength bar : ℚ) (hs : |(strength:ℝ)| ≤ 3/2)
    (χ : ℝ) (hχ : χ ∈ Icc (0:ℝ) (1/7))
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    OwnBox (ordinaryExperiment strength bar χ hχ G hG) 10 := by
  refine TaskPreparations.ordinaryBox (by norm_num) (checkingLinks strength) checkingStart checkingTrace
    bar 20 (fun i ↦ i == 3 || i == 4) (ordinary_admissible strength bar)
    (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) _ rfl (fun _ ↦ rfl) ?_
  · fin_cases i <;> fin_cases j <;> norm_num [checkingLinks,abs_mul] <;> linarith
  · fin_cases i <;> norm_num [checkingStart]
  · fin_cases i <;> norm_num [checkingTrace]
  intro ω h _ t _
  rw [ordinary_world_eq]
  have hb := checking_baseline hχ
  refine ⟨(returned_enclosure _ _ hb.1 hb.2.1 10 checkingCode checking_code t (actionPast t h)).1,?_⟩
  intro b
  change |(mind (ordinaryData strength bar) (ordinary_admissible strength bar)).drift.reward _ b| ≤ 2
  unfold ordinaryData
  rw [table_reward]
  exact returned_delivery _ hb.2.2 10 checkingCode checking_code t (actionPast t h) b

theorem ordinary_event (strength bar : ℚ) (hs : (strength:ℝ) ∈ Icc (0:ℝ) (3/2))
    (χ : ℝ) (hχ : χ ∈ Icc (0:ℝ) (1/7))
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) :
    let E := ordinaryExperiment strength bar χ hχ G hG
    ∃ good : Set Ω, MeasurableSet good ∧ 1-fullFailure 8 ≤ G.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0:ℝ) 10,
          ‖mindActivity ((E.supportHistory ω).state t)-checkingRef strength χ t‖ < 1/10^55 ∧
          ∀ i, |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i-
            checkingRef strength χ t i| < 1/1000000 := by
  let E := ordinaryExperiment strength bar χ hχ G hG
  have hsabs : |(strength:ℝ)| ≤ 3/2 := by rw [abs_of_nonneg hs.1]; exact hs.2
  let B := ordinaryBox strength bar hsabs χ hχ G hG
  obtain ⟨good,hm,_,hp,hb⟩ := certified_event B le_rfl rfl rfl rfl
  refine ⟨good,hm,hp,fun ω hω ↦ ⟨(hb ω hω).1,?_⟩⟩
  have hprod : (strength:ℝ)*χ ≤ 3/14 := by nlinarith [hs.1,hs.2,hχ.1,hχ.2]
  have hγ : (strength:ℝ)*χ ≤ 22/100 := by linarith
  have hbudget : χ+(strength:ℝ)*χ ≤ 46/100 := by linarith [hχ.2]
  have hc := checking_reference_continuous strength χ
  apply ordinary_activity_path (by norm_num) (checkingLinks strength) checkingStart checkingTrace
    bar 20 (fun i ↦ i == 3 || i == 4) (ordinary_admissible strength bar) E rfl ω (hb ω hω).1 rfl
    (fun t ht ↦ ((hb ω hω).2 t ht).1) (fun t ht c ↦ (((hb ω hω).2 t ht).2 c).le)
    (checkingCoreInput χ) (checkingRef strength χ) (checkingTarget strength χ)
    (checking_input_sum _) (checking_columns strength) (checking_rows strength hsabs)
    hc.1 hc.2 (checking_reference_start strength χ) (fun i t ↦ checking_deriv strength χ t i)
    (fun t ht i ↦ checking_reference_branch strength hs.1 hχ.1 ht.1 hγ hbudget i)
    (fun t ht i ↦ checking_reference_target strength hs.1 hχ.1 ht.1 hγ hbudget i)
  intro h _ t _
  rw [ordinary_world_eq]
  have hb := checking_baseline hχ
  exact returned_enclosure _ _ hb.1 hb.2.1 10 checkingCode checking_code t (actionPast t h)

end
end MindFormal.A640Arithmetic

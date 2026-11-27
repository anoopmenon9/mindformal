import MindFormal.Chapters.Ch03.InspectionTiming.Corridor

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SF1.16–18: the complete moving run's native first action, retaining
the source stream's strict past, all focus modes and all twenty-eight noises. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

def winner (sequential : Bool) : Fin 4 := if sequential then 1 else 2
def margin (sequential : Bool) : ℝ := if sequential then 1/50 else 1/200

theorem guard_action (s : PhysicalState 4 2 Unit Unit) (i : Fin 4) :
    mind.reads.guards false s i =
      if i.val < 3 then mind.reads.output (physicalReadState i s)-2/5 else -1 := by
  have hm : mind.reads.outputs i = decide (i.val<3) := rfl
  have hb : mind.reads.actionBar = 2/5 := by norm_num [mind,data,RationalMind.toInstance]
  simp only [PhysicalNativeReads.guards,Bool.false_eq_true,ite_false,hm,hb,decide_eq_true_eq,
    ContinuousMap.coe_mk]

theorem guard_focus (s : PhysicalState 4 2 Unit Unit) (i : Fin 4) :
    mind.reads.guards true s i = mindActivity s.val i-3/100 := by
  have ha : mind.reads.awarenessBar = 1/100 := by norm_num [mind,data,RationalMind.toInstance]
  have hb : mind.reads.attentionBar = 3/100 := by norm_num [mind,data,RationalMind.toInstance]
  simp only [PhysicalNativeReads.guards,ite_true,ContinuousMap.coe_mk,ha,hb,
    (reads (physicalReadState i s)).1]
  change min (mindActivity s.val i-1/100) (mindActivity s.val i-3/100) = _
  rw [min_eq_right (by linarith)]

theorem reference_winner (sequential : Bool) :
    2/5+margin sequential < reference sequential 2 (winner sequential)+
      (utility (winner sequential):ℝ) := by
  cases sequential
  · exact reference_scores.2.1
  · exact reference_scores.1

theorem reference_rivals (sequential : Bool) {t : ℝ} (ht : t ∈ Icc 0 2)
    (i : Fin 4) (hi : i.val<3) (hne : i≠winner sequential) :
    reference sequential t i+(utility i:ℝ) ≤ 2/5-margin sequential := by
  cases sequential
  · exact reference_scores.2.2.2 t ht i hi hne
  · exact reference_scores.2.2.1 t ht i hi hne

theorem error_below_margin (sequential : Bool) : EO < margin sequential := by
  cases sequential <;> norm_num [margin,EO,EX,EV,Q,EW,epsilon,allowance]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (sequential : Bool) (ω : Ω)
local notation "E" => experiment B hB sequential
local notation "G" => StateExperiment.supportHistory (experiment B hB sequential) ω

theorem native_winner (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 2 → ∀ c, |(G).driver t c| < allowance) :
    ∃ t ∈ Icc (0:ℝ) 2,
      (((G).native 2 false).search 0).event = some (t,winner sequential) := by
  let S := (G).native 2 false
  have hreads : (G).reads = mind.reads := rfl
  have hrival {t : ℝ} (ht : t ∈ Icc 0 (firstActTime G 2)) (i : Fin 4)
      (hne : i≠winner sequential) : (G).reads.guards false ((G).realPath t) i < 0 := by
    rw [hreads,guard_action]
    split_ifs with hi
    · have hs := prefix_score B hB sequential ω hω hnoise ht i
      rw [hreads] at hs
      have hb := reference_rivals sequential
        ⟨ht.1,ht.2.trans (firstActTime_mem G 2).2⟩ i hi hne
      have he := error_below_margin sequential
      linarith [(abs_le.mp hs).2]
    · norm_num
  cases he : (S.search 0).event with
  | none =>
    have ht : (2:ℝ) ∈ Icc 0 (firstActTime G 2) := by
      simp [firstActTime,show (((G).native 2 false).search 0).event=none from he]
    have hs := prefix_score B hB sequential ω hω hnoise ht (winner sequential)
    have hw := reference_winner sequential
    have herr := error_below_margin sequential
    have hg : 0 ≤ (G).reads.guards false ((G).realPath 2) (winner sequential) := by
      rw [hreads,guard_action]
      have hi : (winner sequential).val<3 := by cases sequential <;> decide
      rw [ite_eq_left hi]
      rw [hreads] at hs
      linarith [(abs_le.mp hs).1]
    have hdefer := (S.search 0).deferred he 2
      (by rw [S.initial_release]; norm_num) (winner sequential)
    exact False.elim (not_lt_of_ge hg hdefer)
  | some p =>
    obtain ⟨ht0,ht2,hg⟩ := (S.search 0).attained p.1 p.2 he
    rw [S.initial_release] at ht0
    have ht : p.1 ∈ Icc 0 (firstActTime G 2) := by
      rw [firstActTime_of_event G 2 he]
      exact ⟨ht0,le_rfl⟩
    have hp : p.2=winner sequential := by
      by_contra hn
      exact not_lt_of_ge hg (hrival ht p.2 hn)
    refine ⟨p.1,⟨ht0,ht2⟩,?_⟩
    exact congrArg some (Prod.ext rfl hp)

/-- The common measurable noise event forces the specified native act.
There is no supplied trajectory, stream event, fixed focus or winner. -/
theorem native_winner_event (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (sequential : Bool) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-56*Real.exp (-2500) ≤ B.μ.real good ∧
      ∀ ω ∈ good, ∃ t ∈ Icc (0:ℝ) 2,
        ((((experiment B hB sequential).supportHistory ω).native 2 false).search 0).event =
          some (t,winner sequential) := by
  obtain ⟨good,hm,hp,hg⟩ := noise_event B hB sequential
  exact ⟨good,hm,hp,fun ω hω ↦ native_winner B hB sequential ω (hg ω hω).1 (hg ω hω).2⟩

/-- SF1.18's advertised label probability is on the original retained act
record. Native attainment already bounds its time by the horizon two. -/
theorem native_winner_probability (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (sequential : Bool) :
    1-56*Real.exp (-2500) ≤ B.μ.real
      {ω | ((experiment B hB sequential).supportRecord 2 false 0 ω).2 =
        Sum.inl (winner sequential)} := by
  let := B.probability
  obtain ⟨good,_,hp,hg⟩ := native_winner_event B hB sequential
  apply hp.trans
  refine measureReal_mono ?_ (by finiteness)
  intro ω hω
  obtain ⟨t,_,he⟩ := hg ω hω
  have hh := (experiment B hB sequential).support_record_eq 2 false 0 ω
  have htwo : ((2:ℝ≥0):ℝ)=(2:ℝ) := by norm_num
  rw [htwo] at hh
  rw [he] at hh
  change ((experiment B hB sequential).supportRecord 2 false 0 ω).2 = _
  rw [hh]
  rfl

end
end MindFormal.InspectionTiming

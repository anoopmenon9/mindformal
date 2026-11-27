import MindFormal.Example.A595Carried.ActiveEquation
import MindFormal.Run.A595Carried.PreAct

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem drift_eq (ε ω : ℝ) : (mind ε ω).drift=(mind 1 0).drift := rfl

def returned (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  if (h.val 0).2=Sum.inl 1 then after else before

def program : InputProgram 3 where
  read := fun p ↦ returned p.2
  measurable := by
    unfold returned
    apply Measurable.ite (measurableSet_eq_fun
      (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)).snd)
      measurable_const) <;> exact measurable_const
  bound := 3
  bound_nonneg := by norm_num
  bounded := by
    intro p
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤3)).mpr
    intro i
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num [before,after]
  nonnegative := by
    intro p i
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num [before,after]

def calendar : EpisodeCalendar := ⟨0,0,0,horizon⟩

theorem amplitude_eq (ε ω : ℝ) (z : InstanceArguments 3 2 Unit Unit) :
    (mind ε ω).amplitude z=PageFamily.matrix ε := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp only [mind,Source.withDrive,Source.withGain,Source.withAttention,
      data,Nonidentification.data,RationalMind.toInstance,PageFamily.matrix]
  all_goals first | (split_ifs <;> norm_num) | norm_num

/-- Every nontrace coordinate keeps its positive original innovation.
The only feedback is the actual target act's strict-past returned input. -/
def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (ε ω : ℝ) (hε : 0<ε) :
    StateExperiment Ω 3 2 Unit Unit Coord :=
  episodeExperiment (mind ε ω) (admitted hε ω) B hB program
    (fun p i hi ↦ by
      have hs : (mind ε ω).sensed={0,2} := rfl
      rw [hs] at hi
      have hi1 : i=1 := by fin_cases i <;> simp_all
      subst i
      change returned p.2 1=0
      unfold returned
      split_ifs <;> rfl)
    initial calendar (fun _ ↦ ε) (fun _ ↦ hε) (by
      intro z hz c
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,sq_nonneg])

theorem returned_empty : returned (emptyHistory (Fin 3))=before := by
  simp [returned,emptyHistory,emptyActionSlot]

theorem returned_first : returned (firstRecord (1:Fin 3))=after := by
  simp [returned,firstRecord]

theorem firstRecord_focus {t : ℝ} (ht : t∈Ico (0:ℝ) 1) :
    historyPulse 1 (firstRecord (2:Fin 3)) t=focus := by
  funext i
  have he : (∃ k,((firstRecord (2:Fin 3)).val k).2=Sum.inl i ∧
      ((firstRecord (2:Fin 3)).val k).1≤t ∧
      t<((firstRecord (2:Fin 3)).val k).1+1) ↔ i=2 := by
    constructor
    · rintro ⟨k,hk,_⟩
      by_cases hk0 : k=0
      · simpa [firstRecord,hk0] using hk.symm
      · simp [firstRecord,hk0,emptyActionSlot] at hk
    · intro hi
      subst i
      exact ⟨0,by simp [firstRecord],by simpa [firstRecord] using ht.1,
        by simpa [firstRecord] using ht.2⟩
  simp only [historyPulse,he]
  fin_cases i <;> norm_num [focus]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε) (ω : ℝ)

theorem initial_state (z : Ω) :
    ((experiment B hB ε ω hε).supportHistory z).state 0=initial.val :=
  physicalGlobal_state_zero _

theorem initial_focus (z : Ω) (H : ℝ) (hH : 0≤H) :
    ((((experiment B hB ε ω hε).supportHistory z).native H true).search 0).event=some (0,2) := by
  let D := (experiment B hB ε ω hε).supportHistory z
  have hz : D.realPath 0=initial := Subtype.ext (initial_state B hB hε ω z)
  apply RetellingSeparation.event_at_release _ (D.native H true).initial_release hH 2
  · change 0≤(mind ε ω).reads.guards true (D.realPath 0) 2
    rw [hz]
    norm_num [PhysicalNativeReads.guards,mind,Source.withDrive,Source.withGain,
      Source.withAttention,data,Nonidentification.data,RationalMind.toInstance,
      PageFamily.score,physicalReadState,initial,mindActivity,mindValue]
    have h0 := Real.neg_one_lt_tanh (1/10:ℝ)
    have h1 := Real.tanh_lt_one (1/20:ℝ)
    linarith
  · intro j hj _
    change (mind ε ω).reads.scores true (D.realPath 0) j<
      (mind ε ω).reads.scores true (D.realPath 0) 2
    rw [hz]
    fin_cases j <;>
      norm_num [PhysicalNativeReads.scores,mind,Source.withDrive,Source.withGain,
        Source.withAttention,data,Nonidentification.data,RationalMind.toInstance,
        PageFamily.score,physicalReadState,initial,mindActivity,mindValue] at *

end
end MindFormal.A595Carried.Active

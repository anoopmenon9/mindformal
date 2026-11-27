import MindFormal.Example.A595Carried.ActiveReference
import MindFormal.Example.A595Carried.ActiveWorld
import MindFormal.Example.A595Carried.RecallNative
import MindFormal.Run.HomogeneousSplice

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ExactRecall
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := Active.Coord
abbrev State := Active.State
def horizon : ℝ≥0 := 1/100000
def awareness : ℝ := 3*(horizon:ℝ)/140
def noise : ℝ := 1/2000000
def allowance : ℝ := 1/100000000

/-- Exactly RC9.8's primitives, including its two unequal value rates,
moving gain, common native reads and complete positive original noise. -/
def mind (ε : ℝ) : EquationInstance 3 2 Unit Unit Coord :=
  let I := Source.withOutput (Active.mind ε (2/5)) (1/1000)
  {I with
    sensed := Finset.univ
    reads := {I.reads with
      awarenessBar := awareness
      outputs := fun i ↦ decide (i=2)}}

theorem admitted {ε : ℝ} (hε : 0<ε) : InstanceAdmission (mind ε) := by
  have A := Source.withOutput_admitted _ (Active.admitted hε (2/5))
    (by norm_num : (0:ℝ)<1/1000)
  exact {A with
    awareness_nonnegative := by change 0≤ awareness; norm_num [awareness,horizon]
    primary_sensed := fun _ _ ↦ Finset.mem_univ _}

theorem drift_eq (ε : ℝ) : (mind ε).drift=(Active.mind 1 0).drift := rfl
theorem amplitude_eq (ε : ℝ) (z : InstanceArguments 3 2 Unit Unit) :
    (mind ε).amplitude z=PageFamily.matrix ε := Active.amplitude_eq ε (2/5) z
def constantNoise (ε : ℝ) : ConstantInstanceNoise (mind ε) := ⟨_,amplitude_eq ε⟩

abbrev initial := Recall.preparation
def before : Fin 3 → ℝ := ![1,0,0]
abbrev after := Active.before
abbrev focus := Active.focus

def returned (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  if (h.val 0).2=Sum.inl 2 then after else before

def program : InputProgram 3 where
  read := fun p ↦ returned p.2
  measurable := by
    unfold returned
    apply Measurable.ite (measurableSet_eq_fun
      (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)).snd)
      measurable_const) <;> exact measurable_const
  bound := 2
  bound_nonneg := by norm_num
  bounded := by
    intro p
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
    intro i
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num [before,after,Active.before]
  nonnegative := by
    intro p i
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num [before,after,Active.before]

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (high : Bool) :
    StateExperiment Ω 3 2 Unit Unit Coord :=
  episodeExperiment (mind noise) (admitted (by norm_num [noise])) B hB program
    (fun _ i hi ↦ False.elim (hi (Finset.mem_univ i))) (initial high) ⟨0,0,0,horizon⟩
    (fun _ ↦ noise) (fun _ ↦ by norm_num [noise]) (by
      intro z _ c
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,sq_nonneg])

def nativeReference (high : Bool) : PhysicalGlobalData 3 2 Unit Unit :=
  program.nativeReference (mind 1) (admitted (by norm_num)) (initial high)

theorem initial_events (G : PhysicalGlobalData 3 2 Unit Unit) (high : Bool)
    (hi : G.state 0=(initial high).val) (hr : G.reads=(mind 1).reads)
    (H : ℝ≥0) (c : Bool) : ((G.native H c).search 0).event=some (0,2) := by
  have hz : G.realPath 0=initial high := Subtype.ext hi
  apply RetellingSeparation.event_at_release _ (G.native H c).initial_release H.coe_nonneg 2
  · rw [hr,hz]
    cases c <;> norm_num [mind,Source.withOutput,Active.mind,Source.withAttention,
      PhysicalNativeReads.guards,physicalReadState,PageFamily.score,initial,
      Recall.preparation,Recall.initial,mindActivity,mindValue,awareness,horizon,
      Source.withGain,Source.withDrive,Active.data,Nonidentification.data,RationalMind.toInstance]
  · intro j hj hq
    change 0≤ G.reads.guards c (G.realPath 0) j at hq
    rw [hr,hz] at hq ⊢
    cases c
    · fin_cases j <;> norm_num [mind,Source.withOutput,PhysicalNativeReads.guards] at hq
      exact False.elim (hj rfl)
    · fin_cases j <;> norm_num [mind,Source.withOutput,Active.mind,Source.withAttention,
        PhysicalNativeReads.scores,physicalReadState,PageFamily.score,initial,
        Recall.preparation,Recall.initial,mindActivity,mindValue] at *

theorem pulse_eq (G : PhysicalGlobalData 3 2 Unit Unit) (high : Bool)
    (hi : G.state 0=(initial high).val) (hr : G.reads=(mind 1).reads)
    (hp : G.pause true=1) {t : ℝ} (ht : t∈Icc (0:ℝ) horizon) : G.pulse t=focus := by
  have h := first_focus G horizon 2 (initial_events G high hi hr horizon true) ht
    (by rw [hp]; exact ht.2.trans_lt (by norm_num [horizon]))
  rw [h]
  funext i
  fin_cases i <;> norm_num [heldMode,focus,Active.focus]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (high : Bool) (z : Ω)

local notation "G" => StateExperiment.supportHistory (experiment B hB high) z

theorem actual_initial : (G).state 0=(initial high).val := physicalGlobal_state_zero _
theorem actual_reads : (G).reads=(mind 1).reads := rfl
theorem actual_pause (c : Bool) : (G).pause c=1 := by
  change (mind noise).pause c=1
  norm_num [mind,Source.withOutput,Active.mind,
    Source.withAttention,Source.withGain,Source.withDrive,Active.data,
    Nonidentification.data,RationalMind.toInstance]

theorem actual_return (hg : (experiment B hB high).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) horizon) : (G).input t=after := by
  rw [first_return (G) horizon 2
    (initial_events (G) high (actual_initial B hB high z) (actual_reads B hB high z) horizon false)
    ht (by rw [actual_pause]; exact ht.2.trans (by norm_num [horizon]))]
  change (if (experiment B hB high).own.data.toPhysicalNoiseData.Good z then
    returned (firstRecord 2) else 0)=after
  simp [hg,returned,firstRecord]

theorem actual_pulse {t : ℝ} (ht : t∈Icc (0:ℝ) horizon) : (G).pulse t=focus :=
  pulse_eq (G) high (actual_initial B hB high z) (actual_reads B hB high z)
    (actual_pause B hB high z true) ht

end
end MindFormal.A595Carried.ExactRecall

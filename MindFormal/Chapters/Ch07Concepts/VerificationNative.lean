import MindFormal.Chapters.Ch07Concepts.VerificationMeans
import MindFormal.Chapters.Ch10.CompleteRecord
import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The verification latency is a read of the existing global native event,
after picture onset. Priming, its writes, its focus and its clock remain in
the same StateLearning application. No latency or correctness is supplied. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem global_of_finite_event (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    {c : Bool} {k : ℕ} {t : ℝ} {i : Fin N}
    (he : G.finiteEvent H c k=some (t,i)) : G.event c k=some (t,i) := by
  rw [physicalGlobal_event_eq] at he
  cases hg : G.event c k with
  | none => simp [hg,censorNativeEvent] at he
  | some p =>
    by_cases hp : p.1≤H
    · simpa only [hg,censorNativeEvent,ite_eq_left hp] using he
    · simp [hg,censorNativeEvent,hp] at he

/-- A scalar scoring read of the existing first event, with zero used only
for absence. Correctness below excludes that absence. -/
def firstEventTime (E : StateExperiment Ω N n T Λ J) (z : Ω) : ℝ :=
  ((E.supportHistory z).event false 0).elim 0 Prod.fst

theorem firstEventTime_measurable (E : StateExperiment Ω N n T Λ J) :
    Measurable (firstEventTime E) := by
  apply measurable_of_tendsto_metrizable
    (f := fun k : ℕ ↦ fun z ↦ (E.supportRecord (k:ℝ≥0) false 0 z).1)
    (fun k ↦ measurable_fst.comp (E.support_record_measurable _ _ _))
  apply tendsto_pi_nhds.mpr
  intro z
  cases he : (E.supportHistory z).event false 0 with
  | none =>
    have hf (k : ℕ) : (E.supportRecord (k:ℝ≥0) false 0 z).1=0 := by
      rw [E.support_record_eq,physicalGlobal_native_event,physicalGlobal_event_eq,he]
      rfl
    simpa only [firstEventTime,he,Option.elim,hf] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (nhds 0))
  | some p =>
    obtain ⟨m,hm⟩ := exists_nat_ge p.1
    have hf : ∀ᶠ k : ℕ in atTop, (E.supportRecord (k:ℝ≥0) false 0 z).1=p.1 := by
      filter_upwards [eventually_ge_atTop m] with k hk
      have hp : p.1≤(k:ℝ) := hm.trans (by exact_mod_cast hk)
      rw [E.support_record_eq,physicalGlobal_native_event,physicalGlobal_event_eq,he]
      simp [censorNativeEvent,hp]
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ p.1) atTop (nhds p.1)).congr'
      (Filter.EventuallyEq.symm hf)
    simpa only [firstEventTime,he,Option.elim] using h

def correctVerification (E : StateExperiment Ω N n T Λ J) (yes : Fin N)
    (picture : ℝ) : Set Ω :=
  {z | ∃ t, picture≤t ∧ (E.supportHistory z).event false 0=some (t,yes)}

theorem correctVerification_measurable (E : StateExperiment Ω N n T Λ J)
    (yes : Fin N) (picture : ℝ) : MeasurableSet (correctVerification E yes picture) := by
  have he : correctVerification E yes picture =
      ⋃ k : ℕ, {z | picture≤(E.supportRecord (k:ℝ≥0) false 0 z).1 ∧
        (E.supportRecord (k:ℝ≥0) false 0 z).2=Sum.inl yes} := by
    ext z
    constructor
    · rintro ⟨t,hpt,hact⟩
      obtain ⟨k,hk⟩ := exists_nat_ge t
      apply mem_iUnion.mpr
      refine ⟨k,?_⟩
      change picture≤(E.supportRecord (k:ℝ≥0) false 0 z).1 ∧
        (E.supportRecord (k:ℝ≥0) false 0 z).2=Sum.inl yes
      rw [E.support_record_eq,physicalGlobal_native_event,physicalGlobal_event_eq,hact]
      simpa [censorNativeEvent,hk] using hpt
    · intro hz
      obtain ⟨k,hpic,hlabel⟩ := mem_iUnion.mp hz
      have hr := E.support_record_eq (k:ℝ≥0) false 0 z
      rw [physicalGlobal_native_event] at hr
      cases hf : (E.supportHistory z).finiteEvent (k:ℝ≥0) false 0 with
      | none => simp [hr,hf,emptyActionSlot] at hlabel
      | some p =>
        have hrec : E.supportRecord (k:ℝ≥0) false 0 z=(p.1,Sum.inl p.2) := by simpa [hf] using hr
        rw [hrec] at hpic hlabel
        have hlabel' : p.2=yes := Sum.inl.inj hlabel
        exact ⟨p.1,hpic,by simpa [hlabel'] using global_of_finite_event _ _ hf⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  exact (measurableSet_le measurable_const
    (measurable_fst.comp (E.support_record_measurable _ _ _))).inter
      ((measurable_snd.comp (E.support_record_measurable _ _ _))
        (measurableSet_singleton (Sum.inl yes)))

/-- Picture-relative latency is nonnegative by the instrument's scoring;
correctness additionally requires a real YES act after onset. -/
def verificationTime (E : StateExperiment Ω N n T Λ J) (picture : ℝ) (z : Ω) : ℝ :=
  max 0 (firstEventTime E z-picture)

/-- The complete native window and tail, with no first label or response
time as a hypothesis. The tail is exactly the entry's separately justified
correct-response tail; it is not inferred from a finite corridor. -/
theorem verification_native_mean (C : StateLearning Ω N n T Λ J)
    (contained : C.Contained) (input : C.control.εu=0) (yes : Fin N)
    {picture l h H b : ℝ} (hl : 0≤l) (hlh : l≤h) (hhH : h≤H)
    (w : ∀ z ∈ C.run.good, LearningWindowMargins C.run z yes (picture+l) (picture+h))
    (initial : ∀ z (hz : z∈C.run.good), (w z hz).phase≤0)
    (finite : C.control.failure<1)
    (integrable : IntegrableOn (verificationTime C.experiment picture)
      (correctVerification C.experiment yes picture) C.run.data.μ)
    (tail : (∫ z in {z | H<verificationTime C.experiment picture z ∧
        z∈correctVerification C.experiment yes picture},
      verificationTime C.experiment picture z ∂C.run.data.μ)≤b) :
    let correct := correctVerification C.experiment yes picture
    let X := verificationTime C.experiment picture
    1-C.control.failure≤C.run.data.μ.real correct ∧
    (1-C.control.failure)*l≤(∫ z in correct,X z ∂C.run.data.μ)/C.run.data.μ.real correct ∧
    (∫ z in correct,X z ∂C.run.data.μ)/C.run.data.μ.real correct≤
      (h+H*C.control.failure+b)/(1-C.control.failure) := by
  intro correct X
  have hw : ∀ᵐ z ∂C.run.data.μ, z∈C.run.good → z∈correct ∧ X z∈Icc l h := by
    filter_upwards [Logic.own_event_transfer C contained input] with z hown hz
    have hrel : (w z hz).phase≤(C.run.schedule z).release 0 ∧
        (C.run.schedule z).release 0≤picture+h := by
      rw [(C.run.schedule z).initial_release]
      exact ⟨initial z hz,(w z hz).lower_nonneg.trans (w z hz).ordered⟩
    have act := learningRun_window_at C.run z hz 0 yes (w z hz) hrel
    obtain ⟨t,he,ht⟩ := (learningRun_act_iff C.run 0 yes (picture+l) (picture+h) z).mp act
    have hg := global_of_finite_event _ _ (hown hz 0 t yes he)
    have hpic : picture≤t := by linarith [ht.1]
    refine ⟨⟨t,hpic,hg⟩,?_⟩
    change max 0 (firstEventTime C.experiment z-picture)∈Icc l h
    rw [firstEventTime,hg]
    dsimp
    rw [max_eq_right (by linarith : 0≤t-picture)]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact correct_time_mean C.run.data.μ C.run.good correct (learningRun_good_spec C.run).1
    (correctVerification_measurable C.experiment yes picture) X
    (measurable_const.max ((firstEventTime_measurable C.experiment).sub measurable_const))
    integrable (fun _ ↦ le_max_left _ _) hl hlh hhH finite
    (learningRun_good_spec C.run).2.2 hw tail

/-- Three separately primed trials; 0=superordinate, 1=basic, 2=subordinate.
The strict tail-inclusive endpoints, rather than concept order alone,
establish the comparison of actual correct-response means. -/
theorem basic_verification_faster (C : Fin 3 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (yes : Fin 3 → Fin N) (picture l h H b : Fin 3 → ℝ)
    (hl : ∀ i,0≤l i) (hlh : ∀ i,l i≤h i) (hhH : ∀ i,h i≤H i)
    (w : ∀ i,∀ z ∈ (C i).run.good,
      LearningWindowMargins (C i).run z (yes i) (picture i+l i) (picture i+h i))
    (initial : ∀ i z (hz : z∈(C i).run.good),(w i z hz).phase≤0)
    (finite : ∀ i,(C i).control.failure<1)
    (integrable : ∀ i,IntegrableOn (verificationTime (C i).experiment (picture i))
      (correctVerification (C i).experiment (yes i) (picture i)) (C i).run.data.μ)
    (tail : ∀ i,(∫ z in {z | H i<verificationTime (C i).experiment (picture i) z ∧
        z∈correctVerification (C i).experiment (yes i) (picture i)},
      verificationTime (C i).experiment (picture i) z ∂(C i).run.data.μ)≤b i)
    (super : (h 1+H 1*(C 1).control.failure+b 1)/(1-(C 1).control.failure)<
      (1-(C 0).control.failure)*l 0)
    (sub : (h 1+H 1*(C 1).control.failure+b 1)/(1-(C 1).control.failure)<
      (1-(C 2).control.failure)*l 2) :
    let M := fun i ↦
      (∫ z in correctVerification (C i).experiment (yes i) (picture i),
        verificationTime (C i).experiment (picture i) z ∂(C i).run.data.μ)/
          (C i).run.data.μ.real (correctVerification (C i).experiment (yes i) (picture i))
    M 1<M 0 ∧ M 1<M 2 := by
  intro M
  have hb := verification_native_mean (C 1) (contained 1) (input 1) (yes 1)
    (hl 1) (hlh 1) (hhH 1) (w 1) (initial 1) (finite 1) (integrable 1) (tail 1)
  have hs := verification_native_mean (C 0) (contained 0) (input 0) (yes 0)
    (hl 0) (hlh 0) (hhH 0) (w 0) (initial 0) (finite 0) (integrable 0) (tail 0)
  have hd := verification_native_mean (C 2) (contained 2) (input 2) (yes 2)
    (hl 2) (hlh 2) (hhH 2) (w 2) (initial 2) (finite 2) (integrable 2) (tail 2)
  exact ⟨hb.2.2.trans_lt (super.trans_le hs.2.1),hb.2.2.trans_lt (sub.trans_le hd.2.1)⟩

end
end MindFormal.Concepts

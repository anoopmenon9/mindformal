import MindFormal.Chapters.Ch07Concepts.CriterionComparisons
import MindFormal.Chapters.Ch07Concepts.IllustrationTransfers
import MindFormal.Chapters.Ch07Concepts.VerificationNative
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Error probabilities are scored on the constructed native record. The
reference winners and distortion geometry concern the declared encoding,
and the source windows retain the entire acquisition/transfer history. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

section Prototypes
variable {K : ℕ} (C : Fin 4 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 4 → Ω → Fin K → Fin N) (lo hi : Fin 4 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),
      (w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (query : Fin 4 → Fin K) (answer : Fin 4 → Ω → Fin N)

include contained input w initial next

/-- Both new sets separately retain their geometric wrong-winner mass.
The zero prototype comparison is about encoded reference winners; native
emitted-error probabilities are derived; absence is charged to failure. -/
theorem native_prototype_advantage
    (prototype : ∀ z,label 0 z (query 0)=answer 0 z)
    (d : Fin 2 → ℝ)
    (geometry : ∀ b : Fin 2,d b≤(C ⟨b.val+1,by omega⟩).run.data.μ.real
      {z | label ⟨b.val+1,by omega⟩ z (query ⟨b.val+1,by omega⟩)≠
        answer ⟨b.val+1,by omega⟩ z})
    (separated : ∀ b : Fin 2,
      (C ⟨b.val+1,by omega⟩).control.failure+(C 0).control.failure<d b) :
    let error := fun i ↦ (C i).run.data.μ.real {z |
      ∃ o,(consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z (query i)=
        Sum.inl o ∧ o≠answer i z}
    (∀ i,∀ᵐ z∂(C i).run.data.μ,
      z∈(C i).run.good → (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    error 0≤(C 0).control.failure ∧
    ∀ b : Fin 2,d b-(C ⟨b.val+1,by omega⟩).control.failure-(C 0).control.failure≤
      error ⟨b.val+1,by omega⟩-error 0 ∧ error 0<error ⟨b.val+1,by omega⟩ := by
  intro error
  have h i := native_criterion_probability (C i) (contained i) (input i)
    (label i) (lo i) (hi i) (w i) (initial i) (next i)
    (fun z v ↦ ∃ o,v (query i)=Sum.inl o ∧ o≠answer i z)
  have hp : |error 0|≤(C 0).control.failure := by
    have he : {z | ∃ o,(consecutivePlan (C 0).run K (label 0) (lo 0) (hi 0)).label z
        (query 0)=Sum.inl o ∧ o≠answer 0 z}=∅ := by
      ext z
      simp [consecutivePlan,prototype]
    simpa only [he,measureReal_empty,sub_zero] using (h 0).2
  refine ⟨fun i ↦ (h i).1,(le_abs_self _).trans hp,?_⟩
  intro b
  let j : Fin 4 := ⟨b.val+1,by omega⟩
  have hb := (abs_le.mp (h j).2).1
  have hg := geometry b
  have hp' := (abs_le.mp hp).2
  have lower : d b-(C j).control.failure-(C 0).control.failure≤error j-error 0 := by
    have he : {z | ∃ o,
        (consecutivePlan (C j).run K (label j) (lo j) (hi j)).label z (query j)=
          Sum.inl o ∧ o≠answer j z}={z | label j z (query j)≠answer j z} := by
      ext z; simp [consecutivePlan]
    rw [he] at hb
    change -((C j).control.failure)≤error j-
      (C j).run.data.μ.real {z | label j z (query j)≠answer j z} at hb
    change d b≤(C j).run.data.μ.real {z | label j z (query j)≠answer j z} at hg
    linarith
  exact ⟨lower,by have hs := separated b; change (C j).control.failure+_<d b at hs; linarith⟩
end Prototypes

/-- Item-specific support is tested against its own adverse geometry and
all remaining support. This builds the source winner margin, then derives
the first native old-item act and its probability. -/
theorem native_old_item (C : StateLearning Ω N n T Λ J)
    (contained : C.Contained) (input : C.control.εu=0)
    (answer : Ω → Fin N) (lo hi : Ω → ℝ)
    (geometry remainder repeated : Ω → ℝ)
    (hlo : ∀ z∈C.run.good,0≤lo z)
    (ordered : ∀ z∈C.run.good,lo z≤hi z)
    (within : ∀ z∈C.run.good,hi z≤C.horizon)
    (output : ∀ z∈C.run.good,C.run.data.reads.outputs (answer z)=true)
    (score : ∀ z∈C.run.good,C.run.score z (answer z) (hi z)=
      geometry z+remainder z+repeated z)
    (item : ∀ z∈C.run.good,
      C.run.data.reads.actionBar+C.run.error-geometry z-remainder z<repeated z)
    (before : ∀ z∈C.run.good,∀ j,C.run.data.reads.outputs j=true → ∀ t∈Ico 0 (lo z),
      C.run.score z j t<C.run.data.reads.actionBar-C.run.error)
    (rivals : ∀ z∈C.run.good,∀ j,j≠answer z → C.run.data.reads.outputs j=true →
      ∀ t∈Icc 0 (hi z),C.run.score z j t<C.run.data.reads.actionBar-C.run.error) :
    (∀ᵐ z∂C.run.data.μ,z∈C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    1-C.control.failure≤C.run.data.μ.real {z | ∃ t∈Icc (lo z) (hi z),
      (C.experiment.supportHistory z).event false 0=some (t,answer z)} := by
  let w z hz : LearningWindowMargins C.run z (answer z) (lo z) (hi z) :=
    { phase:=0,phase_nonneg:=le_rfl,phase_lower:=hlo z hz,lower_nonneg:=hlo z hz,
      ordered:=ordered z hz,within:=within z hz,output:=output z hz,
      winner:=by rw [score z hz]; linarith [item z hz],
      before:=before z hz,rivals:=rivals z hz }
  have own := (C.own_tube contained input).2.2.1
  refine ⟨own,?_⟩
  have ha : ∀ᵐ z∂C.run.data.μ,z∈C.run.good → ∃ t∈Icc (lo z) (hi z),
      (C.experiment.supportHistory z).event false 0=some (t,answer z) := by
    filter_upwards [Logic.own_event_transfer C contained input] with z hz hg
    have rel : (w z hg).phase≤(C.run.schedule z).release 0 ∧
        (C.run.schedule z).release 0≤hi z := by
      rw [(C.run.schedule z).initial_release]
      exact ⟨by dsimp [w]; exact le_rfl,(hlo z hg).trans (ordered z hg)⟩
    have a := learningRun_window_at C.run z hg 0 (answer z) (w z hg) rel
    obtain ⟨t,he,ht⟩ := (learningRun_act_iff C.run 0 (answer z) (lo z) (hi z) z).mp a
    exact ⟨t,ht,global_of_finite_event _ _ (hz hg 0 t (answer z) he)⟩
  apply (learningRun_good_spec C.run).2.1.trans
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ha)

end
end MindFormal.Concepts

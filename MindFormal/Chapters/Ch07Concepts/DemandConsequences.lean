import MindFormal.Chapters.Ch07Concepts.RatingConsequences
import MindFormal.Chapters.Ch07Concepts.CriterionComparisons
import MindFormal.Chapters.Ch07Concepts.DemandComparisons
import MindFormal.Run.LearningCoordinates
import MindFormal.Tools.HitBounds
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Membership, evocation and sorting read separate coordinates and
instruments. All comparisons charge the complete moving reference error. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Separate membership windows retain both numerical answers at all
three demands. The common correct code is task data; no membership act
is supplied. Reference releases are propagated by the native induction. -/
theorem native_membership {K : ℕ} (C : Fin 3 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (answer : Ω → Fin K → Fin N) (lo hi : Fin 3 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (answer z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ) :
    (∀ i,∀ᵐ z∂μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    1-(∑ i,(C i).control.failure)≤μ.real {z | ∀ i q,
      (consecutivePlan (C i).run K answer (lo i) (hi i)).observed z q=
        Sum.inl (answer z q)} := by
  constructor
  · intro i
    rw [←sameMeasure i]
    exact ((C i).own_tube (contained i) (input i)).2.2.1
  · apply (native_battery_agreement C (fun _ ↦ answer) lo hi w initial next
      μ sameMeasure).trans (measureReal_mono ?_)
    intro z hz i q
    rw [hz i]
    rfl

/-- Held reads may approximate the full reference with a nonzero
residual. Adding that residual to the derived own-noise coordinate error
proves that both actual numerical evocations fall at moderate load.
Indices 0,1 are baseline 7,9; 2,3 are their loaded continuations. -/
theorem native_evocations_fall (C : Fin 4 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (number : Fin 2 → Fin N) (t : ℝ)
    (within : ∀ i,t∈Icc 0 ((C i).horizon:ℝ))
    (held : Fin 4 → ℝ) (residual : Fin 4 → ℝ)
    (enclosure : ∀ i,∀ z∈(C i).run.good,
      |(C i).run.refCoordinate z (.inr (.inl (number ⟨i.val%2,by omega⟩))) t-held i|
        ≤residual i)
    (margin : ∀ b : Fin 2,
      (C ⟨b.val+2,by omega⟩).control.error+residual ⟨b.val+2,by omega⟩+
        (C ⟨b.val,by omega⟩).control.error+residual ⟨b.val,by omega⟩ <
      held ⟨b.val,by omega⟩-held ⟨b.val+2,by omega⟩)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ) :
    1-(∑ i,(C i).control.failure)≤μ.real {z | ∀ b : Fin 2,
      ((C ⟨b.val+2,by omega⟩).experiment.own.data.toPhysicalNoiseData.globalData z).state
         t (.inr (.inl (number b))) <
      ((C ⟨b.val,by omega⟩).experiment.own.data.toPhysicalNoiseData.globalData z).state
         t (.inr (.inl (number b)))} := by
  let good : Set Ω := ⋂ i,(C i).run.good
  have hg : MeasurableSet good := MeasurableSet.iInter fun i ↦
    (learningRun_good_spec (C i).run).1
  have hb : μ.real goodᶜ≤∑ i,(C i).control.failure := by
    rw [show goodᶜ=⋃ i,((C i).run.good)ᶜ by simp [good]]
    exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [←sameMeasure i]
      exact (learningRun_good_spec (C i).run).2.2)
  have ha : ∀ i,∀ᵐ z∂μ,z∈(C i).run.good → ∀ s∈Icc 0 ((C i).horizon:ℝ),
      ((C i).experiment.own.data.toPhysicalNoiseData.globalData z).state s=
        ((C i).run.data.toPhysicalNoiseData.globalData z).state s := by
    intro i
    rw [←sameMeasure i]
    exact (C i).own_eq_run (contained i) (input i)
  have incl : good≤ᵐ[μ] {z | ∀ b : Fin 2,
      ((C ⟨b.val+2,by omega⟩).experiment.own.data.toPhysicalNoiseData.globalData z).state
         t (.inr (.inl (number b))) <
      ((C ⟨b.val,by omega⟩).experiment.own.data.toPhysicalNoiseData.globalData z).state
         t (.inr (.inl (number b)))} := by
    filter_upwards [ae_all_iff.mpr ha] with z hz hgood b
    let a : Fin 4 := ⟨b.val,by omega⟩
    let d : Fin 4 := ⟨b.val+2,by omega⟩
    have hza := mem_iInter.mp hgood a
    have hzd := mem_iInter.mp hgood d
    rw [hz d hzd t (within d),hz a hza t (within a)]
    have ea := abs_le.mp (enclosure a z hza)
    have ed := abs_le.mp (enclosure d z hzd)
    have da := abs_le.mp (learningRun_coordinate_distance (C a).run z hza
      (.inr (.inl (number b))) t (within a))
    have dd := abs_le.mp (learningRun_coordinate_distance (C d).run z hzd
      (.inr (.inl (number b))) t (within d))
    change -(C a).control.error≤_ ∧ _≤(C a).control.error at da
    change -(C d).control.error≤_ ∧ _≤(C d).control.error at dd
    have eqa : (⟨a.val%2,by omega⟩:Fin 2)=b := by apply Fin.ext; dsimp [a]; omega
    have eqd : (⟨d.val%2,by omega⟩:Fin 2)=b := by apply Fin.ext; dsimp [d]; omega
    rw [eqa] at ea
    rw [eqd] at ed
    change (C d).run.coordinate z (.inr (.inl (number b))) t <
      (C a).run.coordinate z (.inr (.inl (number b))) t
    have hm := margin b
    change (C d).control.error+residual d+(C a).control.error+residual a <held a-held d at hm
    linarith [ea.1,ed.2,da.1,dd.2]
  have mass := probReal_add_probReal_compl (μ:=μ) hg
  apply (show 1-(∑ i,(C i).control.failure)≤μ.real good by linarith).trans
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae incl)

/-- A changed winner in a sorting response is an actual finite native
choice, with absence excluded from correctness. The source windows are
separate full-state comparisons for the familiar and correct responses. -/
theorem native_sorting_correction {K : ℕ}
    (C : Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 2 → Ω → Fin K → Fin N) (lo hi : Fin 2 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (query : Fin K) (answer : Ω → Fin N)
    (familiar : ∀ z,label 0 z query≠answer z)
    (correct : ∀ z,label 1 z query=answer z) :
    (∀ i,∀ᵐ z∂(C i).run.data.μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    1-(C 0).control.failure≤(C 0).run.data.μ.real {z |
      (consecutivePlan (C 0).run K (label 0) (lo 0) (hi 0)).observed z query=
        Sum.inl (label 0 z query) ∧ label 0 z query≠answer z} ∧
    1-(C 1).control.failure≤(C 1).run.data.μ.real {z |
      (consecutivePlan (C 1).run K (label 1) (lo 1) (hi 1)).observed z query=
        Sum.inl (answer z)} := by
  have hs i := native_criterion_probability (C i) (contained i) (input i)
    (label i) (lo i) (hi i) (w i) (initial i) (next i)
  refine ⟨fun i ↦ (hs i (fun _ _ ↦ True)).1,?_,?_⟩
  · have h := (hs 0 (fun z v ↦ v query=Sum.inl (label 0 z query) ∧
      label 0 z query≠answer z)).2
    have he : {z | (consecutivePlan (C 0).run K (label 0) (lo 0) (hi 0)).label z query=
        Sum.inl (label 0 z query) ∧ label 0 z query≠answer z}=Set.univ := by
      ext z
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      exact ⟨rfl,familiar z⟩
    rw [he,probReal_univ] at h
    linarith [(abs_le.mp h).1]
  · have h := (hs 1 (fun z v ↦ v query=Sum.inl (answer z))).2
    have he : {z | (consecutivePlan (C 1).run K (label 1) (lo 1) (hi 1)).label z query=
        Sum.inl (answer z)}=Set.univ := by
      ext z
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      exact congrArg Sum.inl (correct z)
    rw [he,probReal_univ] at h
    linarith [(abs_le.mp h).1]

/-- Both candidate qualification clocks are delayed after charging the
full reference-to-held discrepancy and the derived own-noise score error.
The two clocks read candidate scores on the same native state paths. -/
theorem native_answer_processes_delayed
    (C : Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (candidate : Fin 2 → Fin N) (H : ℝ)
    (within : ∀ i,H≤(C i).horizon)
    (held : Fin 2 → Fin 2 → ℝ → ℝ) (residual : Fin 2 → ℝ)
    (enclosure : ∀ i,∀ z∈(C i).run.good,∀ b,∀ t∈Icc 0 H,
      |(C i).run.score z (candidate b) t-held i b t|≤residual i)
    (separated : ∀ b,
      hitTime (held 0 b) ((C 0).run.data.reads.actionBar+
        ((C 0).run.error+residual 0)) 0 H <
      hitTime (held 1 b) ((C 1).run.data.reads.actionBar-
        ((C 1).run.error+residual 1)) 0 H)
    (finite : ∀ b,hitTime (held 1 b) ((C 1).run.data.reads.actionBar+
      ((C 1).run.error+residual 1)) 0 H < ⊤)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ) :
    (1-(C 0).control.failure-(C 1).control.failure≤
      μ.real ((C 0).run.good∩(C 1).run.good)) ∧
    (∀ᵐ z∂μ,z∈(C 0).run.good∩(C 1).run.good →
      ∀ b,hitTime
        (learningScoreActual (C 0).experiment.own.data.toPhysicalNoiseData
          (C 0).run.data.reads.output z (candidate b))
        (C 0).run.data.reads.actionBar 0 H <
        hitTime
        (learningScoreActual (C 1).experiment.own.data.toPhysicalNoiseData
          (C 1).run.data.reads.output z (candidate b))
        (C 1).run.data.reads.actionBar 0 H ∧
      hitTime
        (learningScoreActual (C 1).experiment.own.data.toPhysicalNoiseData
          (C 1).run.data.reads.output z (candidate b))
        (C 1).run.data.reads.actionBar 0 H < ⊤) := by
  have he i : ∀ᵐ z∂μ,z∈(C i).run.good → ∀ t∈Icc 0 ((C i).horizon:ℝ),
      ((C i).experiment.own.data.toPhysicalNoiseData.globalData z).state t=
        ((C i).run.data.toPhysicalNoiseData.globalData z).state t := by
    rw [←sameMeasure i]
    exact (C i).own_eq_run (contained i) (input i)
  constructor
  · have hg : MeasurableSet ((C 0).run.good∩(C 1).run.good) :=
      (learningRun_good_spec (C 0).run).1.inter (learningRun_good_spec (C 1).run).1
    have hb : μ.real ((C 0).run.good∩(C 1).run.good)ᶜ≤
        (C 0).control.failure+(C 1).control.failure := by
      rw [Set.compl_inter]
      apply (measureReal_union_le _ _).trans
      apply add_le_add
      · rw [←sameMeasure 0]; exact (learningRun_good_spec (C 0).run).2.2
      · rw [←sameMeasure 1]; exact (learningRun_good_spec (C 1).run).2.2
    have mass := probReal_add_probReal_compl (μ:=μ) hg
    linarith
  · filter_upwards [ae_all_iff.mpr he] with z hz hgood b
    have distance i (hzi : z∈(C i).run.good) t (ht : t∈Icc 0 H) :
        |learningScoreActual (C i).experiment.own.data.toPhysicalNoiseData
          (C i).run.data.reads.output z (candidate b) t-held i b t|≤
            (C i).run.error+residual i := by
      have htC : t∈Icc 0 ((C i).horizon:ℝ) := ⟨ht.1,ht.2.trans (within i)⟩
      have hp : ((C i).experiment.own.data.toPhysicalNoiseData.globalData z).realPath t=
          ((C i).run.data.toPhysicalNoiseData.globalData z).realPath t :=
        Subtype.ext (hz i hzi t htC)
      have hread : learningScoreActual (C i).experiment.own.data.toPhysicalNoiseData
          (C i).run.data.reads.output z (candidate b) t=
          learningScoreActual (C i).run.data.toPhysicalNoiseData
            (C i).run.data.reads.output z (candidate b) t := by
        unfold learningScoreActual
        rw [hp]
      rw [hread]
      have hd := learning_score_distance (C i).run.control (C i).run.data.reads.output
        (C i).run.output_regular z hzi (candidate b) t htC
      have hr := enclosure i z hzi b t ht
      have ha := abs_sub_le
        (learningScoreActual (C i).run.data.toPhysicalNoiseData
          (C i).run.data.reads.output z (candidate b) t)
        ((C i).run.score z (candidate b) t) (held i b t)
      change |_ - _|≤(C i).run.error at hd
      exact ha.trans (add_le_add hd hr)
    have h0 := hitTime_sandwich (bar:=(C 0).run.data.reads.actionBar) (show (0:ℝ)∈Icc 0 0 by simp)
      (distance 0 hgood.1)
    have h1 := hitTime_sandwich (bar:=(C 1).run.data.reads.actionBar) (show (0:ℝ)∈Icc 0 0 by simp)
      (distance 1 hgood.2)
    exact ⟨h0.2.trans_lt ((separated b).trans_le h1.1),h1.2.trans_lt (finite b)⟩

end
end MindFormal.Concepts

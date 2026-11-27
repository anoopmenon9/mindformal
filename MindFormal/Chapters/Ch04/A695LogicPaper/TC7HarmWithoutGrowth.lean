import MindFormal.Chapters.Ch04.A695LogicPaper.TC7GrowthTest
import MindFormal.Chapters.Ch04.OmissionTests.PairedAccuracy
import MindFormal.Example.A695LogicPaper.TC7ChoosePlan
import MindFormal.Example.A695LogicPaper.TC7PairedEvent
import MindFormal.Example.A695LogicPaper.TC7PlanCoupling
import MindFormal.Example.A695LogicPaper.TC7ReferenceWriter
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory MindFormal.OmissionTests
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The full native TC7 witness. All parameters, original experiments,
reference and events are constructed. The activity derivative test is
impossible, while both complete cue writers have positive margins,
correct support is retained and the first native answer reverses. -/
structure HarmWithoutGrowth (ground : EquationGround Ω Unit)
    (complete : CompletedEquationGround ground) where
  ε : ℝ
  ε_bounds : ε∈Ioc (0 : ℝ) (1/10000000000)
  P : FiniteReadPlan ε
  noise : ℝ
  noise_pos : 0< noise
  no_growth : ¬SinglePointGrowth (smallInstance P.hν P.hlam ε ε_bounds.1 noise).drift
  reference : LearningReference (smallInstance P.hν P.hlam ε ε_bounds.1 noise).drift 1
  reference_path : ∀ t,reference.path t=smallState t
  good : Set Ω
  measurable : MeasurableSet good
  mass : (997/1000 : ℝ) ≤ ground.μ.real good
  records : ∀ ω∈good,
    let stop := planExperiment ε_bounds P noise noise_pos ground complete false
    let cont := planExperiment ε_bounds P noise noise_pos ground complete true
    (stop.supportRecord (planHorizon P) false 0 ω).2=Sum.inl 1 ∧
      (cont.supportRecord (planHorizon P) false 0 ω).2=Sum.inl 0
  retained : ∀ ω∈good,∀ t∈Icc (11/10+P.τ) (planHorizon P : ℝ),
    let stop := (planExperiment ε_bounds P noise noise_pos ground complete false).supportHistory ω
    let cont := (planExperiment ε_bounds P noise noise_pos ground complete true).supportHistory ω
    stop.W t 1 2< cont.W t 1 2 ∧ stop.W t 0 2-stop.W t 1 2< cont.W t 0 2-cont.W t 1 2
  native_writers : ∀ ω∈good,∀ t∈Icc (0 : ℝ) 1,∀ i : Fin 6,i.val<2 →
    let G := (planExperiment ε_bounds P noise noise_pos ground complete true).supportHistory ω
    G.pulse t=heldMode (some 0) ∧
      0< G.W t i 2 ∧ G.W t i 2< mindTrace (G.state t) 2 () ∧
      G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)-
          ∑ j,G.W t i j*G.x t j<0 ∧
      0< assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,2))
  same_input : ∀ t,1< t → planInput P false t=planInput P true t
  same_drivers :
    let stop := planExperiment ε_bounds P noise noise_pos ground complete false
    let cont := planExperiment ε_bounds P noise noise_pos ground complete true
    ∀ᵐ ω ∂ground.μ,∀ t ≤ planHorizon P,∀ c,
      (stop.supportHistory ω).driver t c=(cont.supportHistory ω).driver t c
  accuracy :
    let stop := planExperiment ε_bounds P noise noise_pos ground complete false
    let cont := planExperiment ε_bounds P noise noise_pos ground complete true
    (997/1000 : ℝ) ≤ ground.μ.real (tc7Correct stop (planHorizon P)) ∧
      ground.μ.real (tc7Correct cont (planHorizon P)) ≤ (3/1000 : ℝ) ∧
      (994/1000 : ℝ) ≤ ground.μ.real (tc7Correct stop (planHorizon P))-
        ground.μ.real (tc7Correct cont (planHorizon P)) ∧
      0< ground.μ.real (tc7Correct stop (planHorizon P))-
        ground.μ.real (tc7Correct cont (planHorizon P))

set_option maxHeartbeats 1600000 in
-- The complete witness joins native records, all original rows and the probability accounting.
/-- 04.33.3. E: any completed finite original ground. P: none beyond
that stochastic foundation. C: a constructed positive-noise admitted
mind with exact constant reference activity and no valid TC1 test,
complete positive II writers, a retained common-test reversal of the
first native V answer and the paid positive paired accuracy loss.
All values, D4, the complete pool and native IV/V remain on the own run. -/
theorem native_harm_without_growth (ground : EquationGround Ω Unit)
    (complete : CompletedEquationGround ground) : Nonempty (HarmWithoutGrowth ground complete) := by
  obtain ⟨ε0,hε0,hno⟩ := small_transform_no_growth
  let ε := min ε0 (1/10000000000)/2
  have hε : ε∈Ioc (0 : ℝ) (1/10000000000) := by
    have hp : 0< min ε0 (1/10000000000 : ℝ) := lt_min hε0 (by norm_num)
    exact ⟨half_pos hp,by dsimp only [ε]; linarith [min_le_right ε0 (1/10000000000 : ℝ)]⟩
  have he0 : ε∈Ioc (0 : ℝ) ε0 := ⟨hε.1,by
    dsimp only [ε]
    linarith [min_le_left ε0 (1/10000000000 : ℝ),hε0]⟩
  obtain ⟨P⟩ := exists_finite_read_plan hε
  obtain ⟨δ,hδ,hmargin⟩ := reference_writer_corridor
  obtain ⟨noise,hn,hσb,herror⟩ := exists_small_noise P.hν P.hlam ε hε.1
    (δ:=min (min readStep (1/1000)) δ) P.b_pos
    (lt_min (lt_min read_step_bounds.1.1 (by norm_num)) hδ)
  obtain ⟨B,hB,hprice,hout⟩ := plan_paired_event hε P hn ground complete hσb
    (herror.trans (min_le_left _ _))
  let stop := planExperiment hε P noise hn ground complete false
  let cont := planExperiment hε P noise hn ground complete true
  have hrecords : ∀ ω∈B,(stop.supportRecord (planHorizon P) false 0 ω).2=Sum.inl 1 ∧
      (cont.supportRecord (planHorizon P) false 0 ω).2=Sum.inl 0 :=
    fun ω hω ↦ ⟨(hout ω hω).1,(hout ω hω).2.1⟩
  have hacc := tc7_pair_accuracy stop cont rfl (planHorizon P) B hB
    (by norm_num : (3/1000 : ℝ)<1/2)
    (by change 1-(3/1000 : ℝ) ≤ ground.μ.real B; linarith) hrecords
  refine ⟨{
    ε := ε
    ε_bounds := hε
    P := P
    noise := noise
    noise_pos := hn
    no_growth := hno ε he0 P.ν P.lam P.hν P.hlam noise
    reference := smallReference P.hν P.hlam ε hε.1 noise 1
    reference_path := small_reference_path P.hν P.hlam ε hε.1 noise 1
    good := B
    measurable := hB
    mass := hprice
    records := hrecords
    retained := fun ω hω ↦ (hout ω hω).2.2.1
    native_writers := ?_
    same_input := fun t ht ↦ plan_input_common P ht
    same_drivers := plan_drivers_same hε P hn ground complete
    accuracy := by
      have hgs : stop.ground=ground := rfl
      have hgc : cont.ground=ground := rfl
      rw [hgs,hgc] at hacc
      norm_num at hacc
      simpa only [show (994/1000 : ℝ)=497/500 by norm_num,sub_pos] using hacc
  }⟩
  intro ω hω t ht i hi
  let G := cont.supportHistory ω
  have he := (hout ω hω).2.2.2 t ht
  have hclose : ‖G.state t-smallState t‖ ≤ δ :=
    he.1.trans (herror.trans (min_le_right _ _))
  have hm := hmargin t ht (G.state t) hclose i hi
  have hgain : 0<(writeGain : ℝ) := by norm_num [writeGain]
  have hfields := small_fields P.hν P.hlam ε hε.1 noise G rfl
  have hdrive : G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)=
      examinationDrives i := by
    rw [hfields.2.2.2.2.2.2.2.2.1,he.2.2,he.2.1]
    simp [examinationDrives,heldMode,eq_comm]
  refine ⟨he.2.1,hm.1,hm.2.1,?_,?_⟩
  · rw [hdrive]
    exact hm.2.2.2
  · rw [he.2.2,he.2.1]
    change 0< assembledDrift (smallInstance P.hν P.hlam ε hε.1 noise).drift 0
      (heldMode (some 0)) (G.state t) (.inl (i,2))
    rw [small_cue_writer]
    exact mul_pos hm.2.2.1 hgain

end
end MindFormal.A695LogicPaper.TC7

namespace MindFormal.A695LogicPaper

/-- 04.33.3. The native positive-noise mind is constructed on the supplied
completed original ground. The full examination writer reinforces a wrong
answer while TC1's growing-comparison test is impossible. Continued learning
retains the correct link but widens the wrong lead, reverses the first V
answer under the common release/read, and pays the paired accuracy loss.
No successful writer, comparison, acquired state or winner is assumed. -/
@[clause "04.33" 3]
theorem result_04_33_3_L696 : type_of% @TC7.native_harm_without_growth :=
  @TC7.native_harm_without_growth

end MindFormal.A695LogicPaper

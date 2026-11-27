import MindFormal.Example.RetellingSeparation.GainInitial
import MindFormal.Example.RetellingSeparation.FirstFamily
import MindFormal.Example.RetellingSeparation.Switched.NativeScores
import MindFormal.Example.RetellingSeparation.Switched.QuestionNative
import MindFormal.Example.RetellingSeparation.NativeAnswers
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (ω : Ω)
local notation "L" => experiment s hs G hG Use.original false false preparation
local notation "H" => experiment s hs G hG Use.switched false true preparation
local notation "R" => StateExperiment.supportHistory L ω
local notation "S" => StateExperiment.supportHistory H ω

structure GainCounterexample : Prop where
  common_start : (R).state 0=(S).state 0
  greater : ∀ t ∈ Icc (0:ℝ) horizon,actualGain R t<actualGain S t
  low_writer : writerFactor (R).data.β (actualPresence R cue 0) ((R).x 0 original)
    (actualError R original 0) ((R).W 0 original cue)=79/40
  high_writer : writerFactor (S).data.β (actualPresence S cue 0) ((S).x 0 original)
    (actualError S original 0) ((S).W 0 original cue)=79/40
  low_acceleration : assembledDrift (R).data ((R).input 0) ((R).pulse 0) ((R).state 0)
    (.inl (original,cue))=(3/2)*(79/40)
  high_acceleration : assembledDrift (S).data ((S).input 0) ((S).pulse 0) ((S).state 0)
    (.inl (original,cue))=(5/3)*(79/40)
  final_links : (S).W delay original cue<14 ∧ 27<(R).W delay original cue
  final_contrasts : cueContrast S delay< -13 ∧ 20<cueContrast R delay
  low_answers : NativeAnswers L ω original
  high_answers : NativeAnswers H ω replacement
  high_focus : ∀ t ∈ Icc (0:ℝ) horizon,∀ i,(S).pulse t i=if i=event then 1 else 0
  high_event_value : ∀ t ∈ Icc (0:ℝ) horizon,|(S).v t event 0 ()-1| ≤ innovationAllowance
  high_margin : ∀ t ∈ Icc (0:ℝ) horizon,2/5<(S).x t event-(S).x t rival

theorem gain_counterexample
    (hlo : (L).own.data.toPhysicalNoiseData.Good ω)
    (hhi : (H).own.data.toPhysicalNoiseData.Good ω)
    (blo : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (bhi : ∀ t ≤ horizon, ∀ c, |(S).driver t c| ≤ innovationAllowance)
    (hnoise : ∀ t ≤ horizon, (S).driver t = (R).driver t) :
    GainCounterexample s hs G hG ω := by
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) :
      valueNoise s hs G hG Use.switched false true ω t=
        valueNoise s hs G hG Use.original false false ω t := by
    unfold valueNoise
    rw [hnoise t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)]
  have hlo1 := cue_original_native_answer s hs G hG false ω hlo blo
  have hhi1 := Switched.switched_native_answer s hs G hG true ω hhi bhi
  have hlor := complete_native_ratings s hs G hG Use.original false false ω hlo blo (Or.inl rfl)
    hlo1
  have hhir := Switched.complete_native_ratings s hs G hG Use.switched false true ω hhi bhi rfl hhi1
  have hlinks := switched_delay_weights s hs G hG false true ω hhi bhi
  have hlowlink := (delay_used_cue s hs G hG Use.original false false ω hlo blo original
    (Or.inl ⟨rfl,rfl⟩)).1
  refine ⟨?_,?_,initial_positive_writer s hs G hG Use.original false ω (Or.inl rfl) hlo blo,
    initial_positive_writer s hs G hG Use.switched true ω (Or.inr rfl) hhi bhi,
    initial_accelerated_writer s hs G hG Use.original false ω (Or.inl rfl) hlo blo,
    initial_accelerated_writer s hs G hG Use.switched true ω (Or.inr rfl) hhi bhi,
    ⟨by linarith [hlinks.2.1],hlowlink⟩,⟨?_,delay_preservation s hs G hG false false ω hlo blo⟩,
    native_answers L ω original hlo1 hlor.1 hlor.2,
    native_answers H ω replacement hhi1 hhir.1 hhir.2,
    Switched.complete_native_focus s hs G hG Use.switched false true ω hhi bhi rfl,
    fun t ht ↦ event_value_retention s hs G hG Use.switched false true ω hhi bhi t ht,
    fun t ht ↦ Switched.complete_confidence_margin s hs G hG Use.switched false true ω hhi bhi rfl
      t ht⟩
  · rw [experiment_initial,experiment_initial]
  · exact high_low_gain_strict s hs G hG ω Use.original Use.switched false hlo hhi blo bhi hn
  · unfold cueContrast
    linarith [hlinks.2.1,hlinks.2.2.1]
end
end MindFormal.RetellingSeparation

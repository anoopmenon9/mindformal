import MindFormal.Example.A617Judgment.EpisodeDistractorMargins
import MindFormal.Example.A617Judgment.EpisodePaddedRestEvent
import MindFormal.Tools.A617Judgment.EpisodeBatteryProbability
set_option linter.style.header false

namespace MindFormal.A617Judgment.Distractor
noncomputable section
open Set MeasureTheory Matrix Episodes EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

abbrev SingleClock (B : EquationGround Ω (Coord 3)) :=
  Embedded.ClockRealization B 2 (singleQ.markLaw 2 (by norm_num) single_cap)

def queryWorld (C : PaddedTrainingRead singleQ singleOccupancy)
    (B : EquationGround Ω (Coord 3)) (clock : SingleClock B)
    (K : ℕ) (hTK : (C.T : ℝ) < K) (loaded : Bool) :=
  Embedded.VectorProgram.world C.P B 2 (singleQ.markLaw 2 (by norm_num) single_cap) clock
    exposedEmbedding C.D.U_pos.le C.J.Lq (show 0 < (C.T : ℝ) from C.T_pos) hTK
    cue (input C.P.activity.σ cue loaded) C.P.activity.σ_pos.le
    (fun i ↦ (input_bounds C.P.activity.σ_pos.le cue loaded i).1)
    (fun i ↦ (input_bounds C.P.activity.σ_pos.le cue loaded i).2)

def NativeNamedDeficit (C : PaddedTrainingRead singleQ singleOccupancy)
    (B : EquationGround Ω (Coord 3)) (hB : CompletedEquationGround B) (clock : SingleClock B) :
        Prop :=
  ∃ K : ℕ, ∃ hTK : (C.T : ℝ) < K,
    let H := C.T+C.J.Lq+C.J.H
    let E := fun loaded ↦ experimentWorld C.P B hB H (queryWorld C B clock K hTK loaded)
    let score := fun loaded ω ↦
      mindActivity (((E loaded).supportHistory ω).state H) outcome.castSucc/fixedUnit C
    ∃ S : Set Ω, MeasurableSet S ∧ 98/100 ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ loaded : Bool,
          (E loaded).own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
          (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
            |mindRelation (((E loaded).supportHistory ω).state t) i j-
              padMatrix (learnedMatrix C.P singleQ singleOccupancy C.D.U t) i j| ≤ C.delta) ∧
          (∀ t ∈ Icc (0 : ℝ) H, ∀ i,
            0 ≤ mindActivity (((E loaded).supportHistory ω).state t) i ∧
              mindActivity (((E loaded).supportHistory ω).state t) i ≤ C.J.X) ∧
          |score loaded ω-(if loaded then 4/9 else 1)| ≤ 1/100) ∧
        score true ω < 1 ∧ score true ω < score false ω

set_option maxHeartbeats 2000000 in
-- The two native preparations require a joint event and full score-bound simplification.
theorem native_named_deficit {C : PaddedTrainingRead singleQ singleOccupancy}
    (V : QuietMargins C) (B : EquationGround Ω (Coord 3))
    (hB : CompletedEquationGround B) (clock : SingleClock B) :
    NativeNamedDeficit C B hB clock := by
  let := B.probability
  obtain ⟨K,hTK⟩ := exists_nat_gt (C.T : ℝ)
  refine ⟨K,hTK,?_⟩
  intro H E score
  have hind (loaded : Bool) : ∃ S : Set Ω, MeasurableSet S ∧
      1-C.price 2 ≤ B.μ.real S ∧ ∀ ω ∈ S,
        (E loaded).own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
          |mindRelation (((E loaded).supportHistory ω).state t) i j-
            padMatrix (learnedMatrix C.P singleQ singleOccupancy C.D.U t) i j| ≤ C.delta) ∧
        (∀ t ∈ Icc (0 : ℝ) H, ∀ i,
          0 ≤ mindActivity (((E loaded).supportHistory ω).state t) i ∧
            mindActivity (((E loaded).supportHistory ω).state t) i ≤ C.J.X) ∧
        |score loaded ω-(if loaded then 4/9 else 1)| ≤ 1/100 := by
    obtain ⟨S,hS,hp,hpoint⟩ := padded_rest_event B hB H singleQ
      (presentation_irreducible singleTable singleLabel) singleOccupancy
      (presentation_stationary singleTable singleLabel) (presentation_sum singleTable singleLabel)
      (presentation_positive singleTable singleLabel) 2 (by norm_num) single_cap clock C K hTK
      (by rfl) cue (input C.P.activity.σ cue loaded)
      (fun i ↦ (input_bounds C.P.activity.σ_pos.le cue loaded i).1)
      (fun i ↦ (input_bounds C.P.activity.σ_pos.le cue loaded i).2)
    refine ⟨S,hS,hp,?_⟩
    intro ω hω
    obtain ⟨hg,hs,hacq,hact,z,hz,hzb,hread⟩ := hpoint ω hω
    refine ⟨hg,hs,hacq,hact,?_⟩
    apply normalized_read V loaded
    have hL : VectorQuery.rate 3 C.P.activity.σ 2 < 1 := by
      norm_num [VectorQuery.rate,V.pool]
    let Rerr := C.J.X*Real.exp (-C.P.activity.ν*(1-PageReductions.Query.rate 3
      C.P.activity.σ C.J.M)*C.J.H)+
        (3*4*C.J.X*continuationMatrixError (N := 3) C.P C.delta
          (C.J.Lq+C.J.H) C.J.X C.J.K1 C.J.bw/C.P.activity.σ+4*C.J.bq)/
            (1-PageReductions.Query.rate 3 C.P.activity.σ C.J.M)
    have herr : Rerr=nativeReadError C := by
      dsimp only [Rerr,nativeReadError]
      rw [V.H_eq]
      simp only [NNReal.coe_one,mul_one]
    have hread' : |mindActivity (((E loaded).supportHistory ω).state H)
        outcome.castSucc-z outcome.castSucc| ≤ Rerr :=
      by simpa only
          [Rerr,E,H,queryWorld,NNReal.coe_add,NNReal.coe_ofNat,Nat.cast_ofNat,Nat.reduceAdd,
        show (2 : ℝ)+1=3 by norm_num,show (2 : ℝ)+2=4 by norm_num] using
        hread C.J.H ⟨C.J.H.coe_nonneg,le_rfl⟩ outcome.castSucc
    rw [herr] at hread'
    have hz' : VectorQuery.field C.P.activity.σ C.P.activity.g
        (padMatrix (exposedBank C)) (input C.P.activity.σ cue loaded) z=z := hz
    have hr := rest_share_error C.P.activity.σ_pos C.P.activity.g_pos C.P.activity.g_lt_one
      (by norm_num : (0 : ℝ) ≤ 2) (exposedBank C)
      (fun i j ↦ (V.bank_positive i j).le) (quiet_rows C V) hL cue outcome outcome_ne_cue
      loaded z hz' hread'
    exact hr
  choose S hS hp hpoint using hind
  obtain ⟨hI,hpI⟩ := finite_intersection_probability B.μ S hS (fun _ ↦ C.price 2) hp
  refine ⟨⋂ loaded, S loaded,hI,?_,?_⟩
  · have hh := V.price_small
    simp only [Fintype.sum_bool] at hpI
    linarith
  · intro ω hω
    have hall (loaded : Bool) := hpoint loaded ω (mem_iInter.mp hω loaded)
    refine ⟨hall,?_,?_⟩
    all_goals
      have ht := abs_le.mp (hall true).2.2.2.2
      have hf := abs_le.mp (hall false).2.2.2.2
      norm_num only [ite_true,Bool.false_eq_true,ite_false] at ht hf
      linarith

end
end MindFormal.A617Judgment.Distractor

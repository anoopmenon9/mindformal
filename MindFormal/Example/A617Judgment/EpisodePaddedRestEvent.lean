import MindFormal.Example.A617Judgment.EpisodePaddedAcquisitionWorld
import MindFormal.Example.A617Judgment.EpisodePaddedCornerCertificate
import MindFormal.Example.A617Judgment.EpisodeEmbeddedVectorWorld
import MindFormal.Example.A617Judgment.EpisodeVectorRestPath
import MindFormal.Example.A617Judgment.EpisodeContinuationNoise
set_option linter.style.header false

namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]

def exposedEmbedding : Fin N ↪ Fin (N+1) := ⟨Fin.castSucc,by
  intro i j hij
  exact Fin.ext (congrArg (fun k : Fin (N+1) ↦ k.val) hij)⟩

theorem padded_rest_event (B : EquationGround Ω (Coord (N + 1)))
    (hB : CompletedEquationGround B) (H : ℝ≥0)
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : Embedded.ClockRealization B q (Q.markLaw q hq hcap))
    (C : PaddedTrainingRead Q d) (K : ℕ) (hTK : (C.T : ℝ) < K)
    (hhor : C.T + C.J.Lq + C.J.H ≤ H) (initial : Fin N)
    (u : Fin (N + 1) → ℝ) (hu0 : ∀ i, 0 ≤ u i) (hu : ∀ i, u i ≤ C.P.activity.σ) :
    let W := Embedded.VectorProgram.world C.P B q (Q.markLaw q hq hcap) clock
      exposedEmbedding C.D.U_pos.le C.J.Lq (show 0 < (C.T : ℝ) from C.T_pos) hTK
      initial u C.P.activity.σ_pos.le hu0 hu
    let E := experimentWorld C.P B hB H W
    ∃ S : Set Ω, MeasurableSet S ∧ 1-C.price q ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j-
            padMatrix (learnedMatrix C.P Q d C.D.U t) i j| ≤ C.delta) ∧
        (∀ r ∈ Icc (0 : ℝ) (C.T+C.J.Lq+C.J.H), ∀ i,
          0 ≤ mindActivity ((E.supportHistory ω).state r) i ∧
            mindActivity ((E.supportHistory ω).state r) i ≤ C.J.X) ∧
        (∃ z : Fin (N+1) → ℝ, VectorQuery.field C.P.activity.σ C.P.activity.g C.G u z=z ∧
          (∀ i, 0 ≤ z i ∧ z i ≤ 1-C.P.activity.g) ∧
          ∀ t ∈ Icc (0 : ℝ) C.J.H, ∀ i,
            |mindActivity ((E.supportHistory ω).state (C.T+C.J.Lq+t)) i-z i| ≤
              C.J.X*Real.exp (-C.P.activity.ν*(1-PageReductions.Query.rate (N+1)
                C.P.activity.σ C.J.M)*t)+
                ((N+1)*(N+2)*C.J.X*continuationMatrixError (N := N+1) C.P C.delta
                    (C.J.Lq+C.J.H) C.J.X C.J.K1 C.J.bw/C.P.activity.σ+4*C.J.bq)/
                  (1-PageReductions.Query.rate (N+1) C.P.activity.σ C.J.M)) := by
  intro W E
  let := B.probability
  have hTH : C.T ≤ H :=
    (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ C.J.Lq from zero_le)).trans
      ((le_add_of_nonneg_right (show (0:ℝ≥0) ≤ C.J.H from zero_le)).trans hhor)
  obtain ⟨S,hS,hpS,hacq⟩ := padded_acquisition_event_world C.P B hB H Q hir d hd hds hdpos
    q hq hcap clock C.T C.T_pos hTH K hTK C.D W initial (by
      intro ω hg hs t ht
      rw [Embedded.VectorProgram.input_native C.P B q (Q.markLaw q hq hcap) clock
        exposedEmbedding hB H C.D.U_pos.le C.J.Lq
        (show 0 < (C.T : ℝ) from C.T_pos) hTK initial u C.P.activity.σ_pos.le hu0 hu ω hg ht.1]
      dsimp only [Embedded.VectorProgram.input]
      rw [ite_eq_left ht.2]
      funext i
      change (if (Clock.stoppedWorld K C.T initial t (clock.sample ω)).castSucc=i
        then C.D.U else 0)=(Pi.single (Clock.world (clock.sample ω) K initial t).castSucc C.D.U :
            Fin (N+1) → ℝ) i
      rw [Clock.stoppedWorld_eq_world K C.T initial (clock.sample ω) hs ht.2]
      by_cases hi : (Clock.world (clock.sample ω) K initial t).castSucc=i
      · subst i
        simp
      · simp [hi])
  obtain ⟨A,hA,hpA,hfuture⟩ := tube_event_from C.P B hB H W C.J.bq_pos C.J.bw_pos
    C.T (C.J.Lq+C.J.H) C.J.duration_pos (by simpa only [add_assoc] using hhor)
  have hpair := pair_event_mass B.μ S A hS hA hpS
    ((sub_le_sub_left (min_le_right 1 _) 1).trans hpA)
  obtain ⟨V,hV,hVmass,hpoint⟩ := event_restrict_ae B.μ
    (fun s hs ↦ B.filtration.le 0 _ (hB s hs)) (S∩A) (hS.inter hA) _ hfuture
  refine ⟨V,hV,by rw [hVmass]; exact hpair,?_⟩
  have hDX : 0 ≤ C.D.X := by linarith [C.D.activity_cap,C.P.activity.g_lt_one,C.D.bx_pos]
  have hδ := paddedAcquisitionError_nonneg C.P Q d C.D.z C.D.U_pos.le C.D.amplitude_pos.le
    C.D.Kw_pos.le hDX C.D.bx_pos.le C.D.bw_pos.le C.D.input_clearance C.T.coe_nonneg
  have hG (i j : Fin (N+1)) : |C.G i j| ≤ learnedCeiling C.P Q d C.D.U := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [PaddedTrainingRead.G,padMatrix]
      simp only [Fin.lastCases_last,Pi.zero_apply,abs_zero]
      exact norm_nonneg _
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simp? [PaddedTrainingRead.G,padMatrix,padVector]
        exact norm_nonneg _
      · simpa only [PaddedTrainingRead.G,padMatrix,padVector,Fin.lastCases_castSucc] using
          (learnedMatrix_bound C.P Q hir d hd hds hdpos C.D.amplitude_pos
            C.T.coe_nonneg q hq hcap i j)
  intro ω hω
  obtain ⟨⟨hs,ha⟩,hf⟩ := hpoint ω hω
  obtain ⟨hg,hsimple,_,happrox,hpast,_⟩ := hacq ω hs
  obtain ⟨hnew,hwriter⟩ := hf ha
  let R := E.supportHistory ω
  have hin (r : ℝ) (hr : 0 ≤ r) : R.input r =
      Embedded.VectorProgram.input B q (Q.markLaw q hq hcap) clock exposedEmbedding
        C.D.U C.J.Lq K C.T initial u ω r :=
    Embedded.VectorProgram.input_native C.P B q (Q.markLaw q hq hcap) clock exposedEmbedding
      hB H C.D.U_pos.le C.J.Lq (show 0 < (C.T : ℝ) from C.T_pos) hTK initial u
      C.P.activity.σ_pos.le hu0 hu ω hg hr
  have hblank (r : ℝ) (hr : r ∈ Ioc (C.T : ℝ) (C.T+C.J.Lq)) : R.input r = 0 := by
    rw [hin r (C.T.coe_nonneg.trans hr.1.le)]
    dsimp only [Embedded.VectorProgram.input]
    rw [ite_eq_right (not_le.mpr hr.1),ite_eq_left hr.2]
  have hquery (r : ℝ) (hr : r ∈ Ioc ((C.T : ℝ)+C.J.Lq) (C.T+C.J.Lq+C.J.H)) :
      R.input r = u := by
    have hTr : (C.T : ℝ) < r := by linarith [hr.1,C.J.Lq.coe_nonneg]
    rw [hin r (C.T.coe_nonneg.trans hTr.le)]
    dsimp only [Embedded.VectorProgram.input]
    rw [ite_eq_right (not_le.mpr hTr),ite_eq_right (not_le.mpr hr.1)]
  have hdrive (r : ℝ) (hr : r ∈ Ioc (C.T : ℝ) (C.T+C.J.Lq+C.J.H)) (i : Fin (N+1)) :
      R.input r i ≤ C.P.activity.σ := by
    by_cases hb : r ≤ C.T+C.J.Lq
    · rw [hblank r ⟨hr.1,hb⟩]
      exact C.P.activity.σ_pos.le
    · rw [hquery r ⟨not_le.mp hb,hr.2⟩]
      exact hu i
  obtain ⟨hact,hread⟩ := vector_rest_path C.P B hB H W ω C.T C.D.bx_pos.le hδ C.G u C.J hG
    (happrox C.T ⟨C.T.coe_nonneg,le_rfl⟩) hpast
    (by simpa only [NNReal.coe_add,add_assoc] using hnew)
    (by simpa only [NNReal.coe_add,add_assoc] using hwriter) hdrive hquery
  exact ⟨hg,hsimple,happrox,hact,by simpa only
      [PaddedTrainingRead.delta, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        add_assoc, one_add_one_eq_two]
      using hread⟩

end
end MindFormal.A617Judgment.EpisodeFamily

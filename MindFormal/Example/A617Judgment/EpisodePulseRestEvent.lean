import MindFormal.Example.A617Judgment.EpisodeTwoPulseWorld
import MindFormal.Example.A617Judgment.EpisodePulseRest
import MindFormal.Example.A617Judgment.EpisodeContinuationNoise
import MindFormal.Example.A617Judgment.EpisodeLearnedMatrix
set_option linter.style.header false

/-! Acquisition and the uninterrupted two-pulse continuation on one
measurable original-noise event. Neither endpoint nor learned bank is a
premise; every certificate field is a primitive numerical inequality. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]

theorem two_pulse_rest_event (P : Parameters) (B : EquationGround Ω (Coord N))
    (hB : CompletedEquationGround B) (H : ℝ≥0)
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (T : ℝ≥0) (hT : 0 < T) (K : ℕ) (hTK : (T : ℝ) < K)
    (D : AcquisitionCertificate P Q d T)
    (J : QueryCertificate P (learnedMatrix P Q d D.U T) (learnedCeiling P Q d D.U)
      (acquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z) D.bx)
    (hhor : T + J.Lq + J.H ≤ H) (Hpulse : ℝ≥0) (hH : J.H = Hpulse + Hpulse)
    (initial a b : Fin N) :
    let W := twoPulseWorld P B q (Q.markLaw q hq hcap) clock D.U_pos.le J.Lq Hpulse
      (show 0 < (T : ℝ) from hT) hTK initial a b
    let E := experimentWorld P B hB H W
    ∃ S : Set Ω, MeasurableSet S ∧
      1-min 1 (acquisitionPrice P Q d D.U T D.bx D.bw q D.z+
        PageReductions.Flat.tubePrice N P.sx P.sW J.bq J.bw (J.Lq+J.H)) ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j-learnedMatrix P Q d D.U t i j| ≤
            acquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z) ∧
        (∀ r ∈ Icc (0 : ℝ) (T+J.Lq+J.H), ∀ i,
          0 ≤ mindActivity ((E.supportHistory ω).state r) i ∧
            mindActivity ((E.supportHistory ω).state r) i ≤ J.X) ∧
        (∃ z : Fin N → ℝ, PageReductions.Query.field P.activity.σ P.activity.g
            (learnedMatrix P Q d D.U T) b z=z ∧
          (∀ i, 0 ≤ z i ∧ z i ≤ 1-P.activity.g) ∧
          ∀ t ∈ Icc (0 : ℝ) Hpulse, ∀ i,
            |mindActivity ((E.supportHistory ω).state (T+J.Lq+Hpulse+t)) i-z i| ≤
              J.X*Real.exp (-P.activity.ν*(1-PageReductions.Query.rate N P.activity.σ J.M)*t)+
                (N*(N+1)*J.X*continuationMatrixError (N := N) P
                    (acquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z)
                    (J.Lq+J.H) J.X J.K1 J.bw/P.activity.σ+4*J.bq)/
                  (1-PageReductions.Query.rate N P.activity.σ J.M)) := by
  intro W E
  let := B.probability
  have hTH : T ≤ H :=
    (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ J.Lq from zero_le)).trans
      ((le_add_of_nonneg_right (show (0:ℝ≥0) ≤ J.H from zero_le)).trans hhor)
  obtain ⟨S,hS,hpS,hacq⟩ := acquisition_event_world P B hB H Q hir d hd hds hdpos
    q hq hcap clock T hT hTH K hTK D W initial (by
      intro ω hg hs t ht
      rw [twoPulse_input_native P B q (Q.markLaw q hq hcap) clock hB H D.U_pos.le
        J.Lq Hpulse (show 0 < (T : ℝ) from hT) hTK initial a b ω hg ht.1]
      dsimp only [twoPulseInput]
      rw [ite_eq_left ht.2]
      funext i
      dsimp only [trainInput,portSignal]
      simp only [Clock.stoppedWorld_eq_world K T initial (clock.sample ω) hs ht.2]
      by_cases hi : Clock.world (clock.sample ω) K initial t=i
      · subst i
        simp
      · simp [hi])
  obtain ⟨A,hA,hpA,hfuture⟩ := tube_event_from P B hB H W J.bq_pos J.bw_pos
    T (J.Lq+J.H) J.duration_pos (by simpa only [add_assoc] using hhor)
  have hpair := pair_event_mass B.μ S A hS hA hpS
    ((sub_le_sub_left (min_le_right 1 _) 1).trans hpA)
  obtain ⟨V,hV,hVmass,hpoint⟩ := event_restrict_ae B.μ
    (fun s hs ↦ B.filtration.le 0 _ (hB s hs)) (S∩A) (hS.inter hA) _ hfuture
  refine ⟨V,hV,by rw [hVmass]; exact hpair,?_⟩
  have hDX : 0 ≤ D.X := by linarith [D.activity_cap,P.activity.g_lt_one,D.bx_pos]
  have hδ := acquisitionError_nonneg P Q d D.z D.U_pos.le D.amplitude_pos.le
    D.Kw_pos.le hDX D.bx_pos.le D.bw_pos.le D.input_clearance T.coe_nonneg
  have hG := learnedMatrix_bound P Q hir d hd hds hdpos D.amplitude_pos
    T.coe_nonneg q hq hcap
  intro ω hω
  obtain ⟨⟨hs,ha⟩,hf⟩ := hpoint ω hω
  obtain ⟨hg,hsimple,_,happrox,hpast,_⟩ := hacq ω hs
  obtain ⟨hnew,hwriter⟩ := hf ha
  let R := E.supportHistory ω
  have hin (r : ℝ) (hr : 0 ≤ r) : R.input r =
      twoPulseInput P B q (Q.markLaw q hq hcap) clock D.U J.Lq Hpulse K T initial a b ω r :=
    twoPulse_input_native P B q (Q.markLaw q hq hcap) clock hB H D.U_pos.le J.Lq Hpulse
      (show 0 < (T : ℝ) from hT) hTK initial a b ω hg hr
  have hblank (r : ℝ) (hr : r ∈ Ioc (T : ℝ) (T+J.Lq)) : R.input r = 0 := by
    rw [hin r (T.coe_nonneg.trans hr.1.le)]
    dsimp only [twoPulseInput]
    rw [ite_eq_right (not_le.mpr hr.1),ite_eq_left hr.2]
  have hquery (r : ℝ) (hr : r ∈ Ioc ((T : ℝ)+J.Lq) (T+J.Lq+J.H)) :
      R.input r = Pi.single (if r-((T : ℝ)+J.Lq) ≤ Hpulse then a else b) P.activity.σ := by
    have hTr : (T : ℝ) < r := by linarith [hr.1,J.Lq.coe_nonneg]
    rw [hin r (T.coe_nonneg.trans hTr.le)]
    dsimp only [twoPulseInput]
    rw [ite_eq_right (not_le.mpr hTr),ite_eq_right (not_le.mpr hr.1)]
    by_cases hc : r ≤ (T : ℝ)+J.Lq+Hpulse
    · rw [ite_eq_left hc,ite_eq_left (by linarith)]
    · rw [ite_eq_right hc,ite_eq_right (by linarith)]
  have hu (r : ℝ) (hr : r ∈ Ioc (T : ℝ) (T+J.Lq+J.H)) (i : Fin N) :
      R.input r i ≤ P.activity.σ := by
    by_cases hb : r ≤ T+J.Lq
    · rw [hblank r ⟨hr.1,hb⟩]
      exact P.activity.σ_pos.le
    · rw [hquery r ⟨not_le.mp hb,hr.2⟩]
      simp only [Pi.single_apply]
      split_ifs <;> simp only [le_refl,P.activity.σ_pos.le]
  obtain ⟨hact,hread⟩ := two_pulse_rest_path P B hB H W ω T D.bx_pos.le hδ
    (learnedMatrix P Q d D.U T) a b Hpulse Hpulse.coe_nonneg J
      (by exact_mod_cast hH) hG
    (happrox T ⟨T.coe_nonneg,le_rfl⟩) hpast
    (by simpa only [NNReal.coe_add,add_assoc] using hnew)
    (by simpa only [NNReal.coe_add,add_assoc] using hwriter) hu hquery
  exact ⟨hg,hsimple,happrox,hact,hread⟩

end
end MindFormal.A617Judgment.EpisodeFamily

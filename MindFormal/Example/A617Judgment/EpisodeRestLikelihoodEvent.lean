import MindFormal.Example.A617Judgment.EpisodeAcquisitionEvent
import MindFormal.Example.A617Judgment.EpisodeContinuationNoise
import MindFormal.Example.A617Judgment.EpisodeLearnedMatrix
import MindFormal.Example.A617Judgment.EpisodeBlankQueryFrozen
import MindFormal.Example.A617Judgment.EpisodeLikelihoodComparison
set_option linter.style.header false

/-! N3 and N5 on one original experiment. Neither independent histories,
a frozen writer, a reset, nor a supplied acquisition/read event is used. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (P : Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0)

theorem rest_likelihood_event
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (C : ClockRealization B q (Q.markLaw q hq hcap))
    (T : ℝ≥0) (hT : 0 < T) (K : ℕ) (hTK : (T : ℝ) < K)
    (D : AcquisitionCertificate P Q d T)
    (J : QueryCertificate P (learnedMatrix P Q d D.U T) (learnedCeiling P Q d D.U)
      (acquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z) D.bx)
    (hhor : T + J.Lq + J.H ≤ H) (initial e : Fin N) :
    let W := programWorld P B q (Q.markLaw q hq hcap) C D.U_pos.le J.Lq
      (show 0 < (T : ℝ) from hT) hTK initial e
    let E := experimentWorld P B hB H W
    ∃ S : Set Ω, MeasurableSet S ∧
      1-min 1 (acquisitionPrice P Q d D.U T D.bx D.bw q D.z+
        PageReductions.Flat.tubePrice N P.sx P.sW J.bq J.bw (J.Lq+J.H)) ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (C.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j - learnedMatrix P Q d D.U t i j| ≤
            acquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z) ∧
        (∀ r ∈ Icc (0 : ℝ) (T + J.Lq + J.H), ∀ i,
          0 ≤ mindActivity ((E.supportHistory ω).state r) i ∧
            mindActivity ((E.supportHistory ω).state r) i ≤ J.X) ∧
        (∀ i, i ≠ e →
          |mindActivity ((E.supportHistory ω).state (T + J.Lq + J.H)) i-
            max (queryC (1 / 2 - P.activity.g) (learnedMatrix P Q d D.U T) e i/
              (2*P.activity.σ+queryB (1 / 2 - P.activity.g) (learnedMatrix P Q d D.U T) e)-
                P.activity.g) 0| ≤
            (1-P.activity.g)*Real.exp
              (-P.activity.ν*(1-PageReductions.Query.rate N P.activity.σ J.M)*J.H)+
            (1 / 2 - P.activity.g)*(PageReductions.Query.rate N P.activity.σ J.M)^2/
              (1-PageReductions.Query.rate N P.activity.σ J.M)+
            continuationActivityError (N := N) P J.M
              (acquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z)
              (J.Lq+J.H) J.Lq J.X J.K1 J.bq J.bw) := by
  intro W E
  obtain ⟨x,z,hx,_,_,_,_,_,hrest,hsettle⟩ := frozen_likelihood P
    (learnedMatrix P Q d D.U T) J.M_nonneg J.H e J.cutoff J.row_bound J.query_contract
  let := B.probability
  have hLq := J.Lq.coe_nonneg
  have hJH := J.H.coe_nonneg
  have hhorR : (T : ℝ) + J.Lq+J.H ≤ H := by exact_mod_cast hhor
  have hTH : T ≤ H := by exact_mod_cast (show (T : ℝ) ≤ H by linarith)
  obtain ⟨S,hS,hpS,hacq⟩ := acquisition_event P B hB H Q hir d hd hds hdpos
    q hq hcap C T hT hTH K hTK D J.Lq initial e
  obtain ⟨A,hA,hpA,hfuture⟩ := tube_event_from P B hB H W J.bq_pos J.bw_pos
    T (J.Lq+J.H) J.duration_pos
    (by simpa only [add_assoc] using hhor)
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
      programInput P B q (Q.markLaw q hq hcap) C D.U J.Lq K T initial e ω r :=
    program_input_native P B q (Q.markLaw q hq hcap) C hB H D.U_pos.le J.Lq
      (show 0 < (T : ℝ) from hT) hTK initial e ω hg hr
  have hblank (r : ℝ) (hr : r ∈ Ioc (T : ℝ) (T + J.Lq)) : R.input r = 0 := by
    rw [hin r (T.coe_nonneg.trans hr.1.le)]
    dsimp only [programInput]
    rw [ite_eq_right (not_le.mpr hr.1),ite_eq_left hr.2]
  have hquery (r : ℝ) (hr : r ∈ Ioc ((T : ℝ) + J.Lq) (T + J.Lq + J.H)) :
      R.input r = Pi.single e P.activity.σ := by
    have hTr : (T : ℝ) < r := by linarith [hr.1]
    rw [hin r (T.coe_nonneg.trans hTr.le)]
    dsimp only [programInput]
    rw [ite_eq_right (not_le.mpr hTr),ite_eq_right (not_le.mpr hr.1)]
  have hu (r : ℝ) (hr : r ∈ Ioc (T : ℝ) (T + J.Lq + J.H)) (i : Fin N) :
      R.input r i ≤ P.activity.σ := by
    by_cases hb : r ≤ T + J.Lq
    · rw [hblank r ⟨hr.1,hb⟩]
      exact P.activity.σ_pos.le
    · rw [hquery r ⟨not_le.mp hb,hr.2⟩]
      by_cases hi : i=e
      · simp only [hi,Pi.single_eq_same,le_refl]
      · simpa only [Pi.single_eq_of_ne hi] using P.activity.σ_pos.le
  obtain ⟨hact,hread⟩ := blank_query_frozen_path P B hB H W ω T D.bx_pos.le hδ
    (learnedMatrix P Q d D.U T) e J hG (happrox T ⟨T.coe_nonneg,le_rfl⟩) hpast
    (by simpa only [NNReal.coe_add,add_assoc] using hnew)
    (by simpa only [NNReal.coe_add,add_assoc] using hwriter) hu hblank hquery x hx
  refine ⟨hg,hsimple,happrox,hact,?_⟩
  intro i hie
  have hn := hread J.H ⟨J.H.coe_nonneg,le_rfl⟩ i
  have hs : |x J.H i-z i| ≤ (1-P.activity.g)*Real.exp
      (-P.activity.ν*(1-PageReductions.Query.rate N P.activity.σ J.M)*J.H) := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (norm_le_pi_norm (x J.H-z) i).trans (hsettle J.H ⟨J.H.coe_nonneg,le_rfl⟩)
  have hr := hrest i hie
  have h1 := abs_sub_le (mindActivity ((E.supportHistory ω).state (T+J.Lq+J.H)) i)
    (x J.H i) (max (queryC (1 / 2 - P.activity.g) (learnedMatrix P Q d D.U T) e i/
      (2*P.activity.σ+queryB (1 / 2 - P.activity.g) (learnedMatrix P Q d D.U T) e)-
        P.activity.g) 0)
  have h2 := abs_sub_le (x J.H i) (z i)
    (max (queryC (1 / 2 - P.activity.g) (learnedMatrix P Q d D.U T) e i/
      (2*P.activity.σ+queryB (1 / 2 - P.activity.g) (learnedMatrix P Q d D.U T) e)-
        P.activity.g) 0)
  linarith


end
end MindFormal.A617Judgment.EpisodeFamily

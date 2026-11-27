import MindFormal.Example.A617Judgment.EpisodePaddedTrainingChoice
import MindFormal.Example.A617Judgment.EpisodePaddedCornerIdentity
import MindFormal.Tools.A617Judgment.EpisodePadding
import MindFormal.Example.A617Judgment.EpisodeCornerLearning
import MindFormal.Example.A617Judgment.EpisodeCornerErrorIdentity
import MindFormal.Example.A617Judgment.EpisodeQueryParameters
import MindFormal.Tools.A617Judgment.EpisodeCornerAttainability
import MindFormal.Tools.A617Judgment.EpisodeFiniteMargins
set_option linter.style.header false

/-! A finite native N3/N5 certificate exists at a prescribed bank
precision, acquisition error and failure price. The two writers and
all positive original innovations remain live at every chosen point. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Matrix Episodes PageReductions.Query
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]

structure PaddedTrainingRead (Q : Generator (Fin N)) (d : Fin N → ℝ) where
  P : Parameters
  T : ℝ≥0
  T_pos : 0 < T
  D : PaddedAcquisitionCertificate P Q d T
  J : QueryCertificate P (padMatrix (learnedMatrix P Q d D.U T)) (learnedCeiling P Q d D.U)
    (paddedAcquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z) D.bx

namespace PaddedTrainingRead
variable {Q : Generator (Fin N)} {d : Fin N → ℝ} (C : PaddedTrainingRead Q d)
def G : Fin (N+1) → Fin (N+1) → ℝ := padMatrix (learnedMatrix C.P Q d C.D.U C.T)
def delta : ℝ := paddedAcquisitionError C.P Q d C.D.U C.T C.D.Kw C.D.X C.D.bx C.D.bw C.D.z
def price (q : ℝ≥0) : ℝ := min 1 (paddedAcquisitionPrice C.P Q d C.D.U C.T C.D.bx C.D.bw q C.D.z+
  PageReductions.Flat.tubePrice (N+1) C.P.sx C.P.sW C.J.bq C.J.bw (C.J.Lq+C.J.H))
end PaddedTrainingRead

theorem padded_finite_corner_read (P : Parameters) (Q : Generator (Fin N))
    (hir : Q.Irreducible) (d : Fin N → ℝ) (hd : d ᵥ* Q.Q = 0)
    (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (hg : P.activity.g < 1 / 4) (hσ : 8 * ((N : ℝ) + 2) < P.activity.σ)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    {γ δ rmax bq bwq qfail : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1 / 4)
    (hrmax : 0 < rmax) (hbq : 0 < bq) (hbq1 : bq < 1 / 8)
    (hbwq : 0 < bwq) (hbwq1 : bwq < 1 / 4) (hqfail : 0 < qfail) :
    ∃ C : PaddedTrainingRead Q d,
      C.P.activity.σ = P.activity.σ ∧ C.P.activity.g = P.activity.g ∧ C.P.rate = P.rate ∧
      C.D.U = C.P.activity.ν ∧ C.P.activity.ν⁻¹ < rmax ∧
      (1-P.activity.g)/2 < amplitude C.P C.D.U ∧ learnedCeiling C.P Q d C.D.U < 2 ∧
      C.J.M = 2 ∧ C.J.K1 = 4 ∧ C.J.X = 3/2 ∧ C.J.Lq = 1 ∧ C.J.H = 1 ∧
      C.J.bq = bq ∧ C.J.bw = bwq ∧
      (∀ i j : Fin N, 0 < C.G i.castSucc j.castSucc) ∧
      (∀ i j, |C.G i.castSucc j.castSucc-bindingRow Q d (amplitude C.P C.D.U) C.P.rate i j| < γ) ∧
      C.delta < δ ∧ C.P.m*2*force (flat (N := N+1) C.P) C.P.activity.σ (3/2) 4 < δ ∧
      C.price q < qfail := by
  classical
  have hN : 0 < (N : ℝ) := by exact_mod_cast (NeZero.pos N)
  have hg1 : P.activity.g < 1 := by linarith
  have hAhalf : 0 < (1-P.activity.g)/2 := by linarith
  obtain ⟨ρ,hρ,hmargin⟩ := finite_positive_margin
    (fun p : Fin N × Fin N ↦ bindingRow Q d ((1-P.activity.g)/2) P.rate p.1 p.2)
    (fun p ↦ bindingRow_pos Q hir d hdpos hAhalf P.rate_pos p.1 p.2)
  let γ' := min γ (min (ρ/2) (1/(N : ℝ)))
  have hγ' : 0 < γ' := by dsimp [γ']; positivity
  let r := min rmax (min (1/8) (1/(((N+1 : ℕ) : ℝ)*(9/2)+1)))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨dose,t,hdose,ht,ht1,htr,hAt,hceil,hpop,hbank⟩ :=
    finite_corner_with_population Q hir d hd hds hdpos P.rate_pos P.activity.g_pos hg1
      P.activity.σ q hq hcap hγ' (show 0 < δ/4 by positivity) hr (N+1) 3 (3/2)
  have htrmax : t < rmax := htr.trans_le (min_le_left _ _)
  have ht8 : t < 1/8 := htr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htU : t < 1/(((N+1 : ℕ) : ℝ)*(9/2)+1) :=
    htr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hAt0 : 0 < cornerAmplitude P.activity.σ P.activity.g t := hAhalf.trans hAt
  let P0 := finiteCorner P t ht ht1
  have hA0 : 0 < amplitude P0 t⁻¹ := by rwa [finiteCorner_amplitude]
  have hceil0 : learnedCeiling P0 Q d t⁻¹ < 2 := by rwa [finiteCorner_ceiling]
  have hcore : paddedPopulationBill P0 Q d t⁻¹ dose 3 (3/2) t < δ/4 := by
    dsimp only [paddedPopulationBill]
    rwa [finiteCorner_populationError_count (N+1)]
  let bw := δ/(8*Real.exp (dose*matrixBound P0 (3/2) (N+1)))
  have hbw : 0 < bw := by dsimp [bw]; positivity
  obtain ⟨R,hR,hR1,herr,hrel,hprice,hcont⟩ := padded_finite_training_choice P0 Q d
    (inv_pos.mpr ht).le hA0.le hdose ht hδ (by norm_num : (0 : ℝ) < 2)
    hbq hbwq hqfail hcore (by linarith) q
    (FW := force (flat (N := N+1) P0) P0.activity.σ (3/2) 4)
  let P' := slowParameters P0 dose R t bw hdose hR ht hbw
  let G : Matrix (Fin N) (Fin N) ℝ := learnedMatrix P' Q d t⁻¹ (R^4)
  have hGeq (i : Fin N) : G i = matrixLearningCoordinates
      (cornerMatrix Q d P.rate P.activity.σ P.activity.g t i) 1
      (cornerForce Q d P.rate P.activity.σ P.activity.g t i) dose :=
    corner_slow_learnedMatrix P Q hir d hd hds hdpos ht ht1 hAt0 hdose hR hbw q hq hcap i
  have hgap (i j : Fin N) :
      |G i j-bindingRow Q d (amplitude P' t⁻¹) P'.rate i j| < γ' := by
    change |G i j-bindingRow Q d (amplitude P0 t⁻¹) P.rate i j| < γ'
    rw [finiteCorner_amplitude,hGeq]
    exact hbank i j
  have hA' : 0 < amplitude P' t⁻¹ := hA0
  have hA'1 : amplitude P' t⁻¹ < 1 := by
    change amplitude P0 t⁻¹ < 1
    rw [finiteCorner_amplitude]
    exact cornerAmplitude_lt_one P.activity.σ_pos P.activity.g_pos ht
  have hpositive (i j : Fin N) : 0 < G i j := by
    have hm := (hmargin (i,j)).trans_le
      (bindingRow_mono_amplitude Q d hdpos P.rate_pos hAt.le i j)
    have he := (abs_lt.mp (hgap i j)).1
    have hγρ : γ' ≤ ρ/2 := (min_le_right _ _).trans (min_le_left _ _)
    change 0 < G i j
    change -γ' < G i j-bindingRow Q d (amplitude P0 t⁻¹) P.rate i j at he
    rw [finiteCorner_amplitude] at he
    linarith
  have hrows (i : Fin N) : ∑ j, |G i j| ≤ 2 := by
    apply approximation_row_bound (bindingRow Q d (amplitude P' t⁻¹) P'.rate) G
      (fun i j ↦ bindingRow_nonneg Q d hdpos hA'.le P'.rate_pos i j)
      (fun i ↦ (bindingRow_sum Q d hd hdpos P'.rate_pos _ i).le.trans hA'1.le)
      (fun i j ↦ (hgap i j).le)
    have hnγ : γ' ≤ 1/(N : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    simpa only [Fintype.card_fin,mul_one_div_cancel (ne_of_gt hN)] using
      mul_le_mul_of_nonneg_left hnγ hN.le
  have hclear : ((N+1 : ℕ) : ℝ)*3*(3/2) < t⁻¹ := by
    have hh := (lt_div_iff₀ (show 0 < ((N+1 : ℕ) : ℝ)*(9/2)+1 by positivity)).mp htU
    rw [← one_div t]
    apply (lt_div_iff₀ ht).mpr
    nlinarith
  let T : ℝ≥0 := ⟨R^4,by positivity⟩
  let D : PaddedAcquisitionCertificate P' Q d T := {
    U := t⁻¹, Kw := 3, X := 3/2, bx := t, bw := bw, z := fun _ ↦ R^3
    U_pos := inv_pos.mpr ht, Kw_pos := by norm_num, bx_pos := ht, bw_pos := hbw
    z_pos := fun _ ↦ by positivity
    amplitude_pos := hA'
    activity_cap := by change 1-P.activity.g+2*t < 3/2; linarith [P.activity.g_pos]
    quiet_cap := by norm_num
    input_clearance := hclear
    relation_cap := hrel }
  have hσ0 : 0 < 1-((N+1 : ℕ) : ℝ)*4/P.activity.σ := by
    apply sub_pos.mpr
    apply (div_lt_one P.activity.σ_pos).mpr
    push_cast
    linarith
  have hL : rate (N+1) P.activity.σ 2 < 1 := by
    unfold rate
    apply (div_lt_one P.activity.σ_pos).mpr
    push_cast
    linarith
  let J : QueryCertificate P' (padMatrix (learnedMatrix P' Q d D.U T))
      (learnedCeiling P' Q d D.U)
      (paddedAcquisitionError P' Q d D.U T D.Kw D.X D.bx D.bw D.z) D.bx := {
    Lq := 1, H := 1, bq := bq, bw := bwq, X := 3/2, K1 := 4, M := 2
    duration_pos := by norm_num
    bq_pos := hbq, bw_pos := hbwq, K1_pos := by norm_num, M_nonneg := by norm_num
    activity_cap := by change 1-P.activity.g+2*(t+bq) < 3/2; linarith [P.activity.g_pos]
    quiet_cap := by norm_num
    cutoff := by change P.activity.g < 1/2; linarith
    blank_contract := by change ((N+1 : ℕ) : ℝ)*4/P.activity.σ < 1; linarith
    row_bound := by
      change ∀ i, ∑ j, |padMatrix G i j| ≤ 2
      intro i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp [padMatrix]
      · simpa [padMatrix,padVector,Fin.sum_univ_castSucc] using hrows i
    query_contract := hL
    relation_cap := by
      change learnedCeiling P0 Q d t⁻¹+
        (paddedAcquisitionError P' Q d t⁻¹ (R^4) 3 (3/2) t bw (fun _ ↦ R^3)+
          P'.m*(1+1)*force (flat (N := N+1) P') P'.activity.σ (3/2) 4+bwq) < 4
      change P'.m*2*force (flat (N := N+1) P') P'.activity.σ (3/2) 4 < δ at hcont
      nlinarith }
  let C : PaddedTrainingRead Q d := ⟨P',T,show 0 < T by exact pow_pos hR _,D,J⟩
  refine ⟨C,rfl,rfl,rfl,rfl,?_,?_,hceil0,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,herr,?_,?_⟩
  · simpa only [C,P',P0,slowParameters,retune,finiteCorner,inv_inv] using htrmax
  · change (1-P.activity.g)/2 < amplitude P0 t⁻¹
    rwa [finiteCorner_amplitude]
  · intro i j
    change 0 < padMatrix G i.castSucc j.castSucc
    rw [padMatrix_active]
    exact hpositive i j
  · intro i j
    change |padMatrix G i.castSucc j.castSucc-bindingRow Q d
      (amplitude P' (t⁻¹)) P'.rate i j| < γ
    rw [padMatrix_active]
    exact (hgap i j).trans_le (min_le_left _ _)
  · exact hcont
  · change min 1 (paddedAcquisitionPrice P' Q d t⁻¹ (R^4) t bw q (fun _ ↦ R^3)+
      PageReductions.Flat.tubePrice (N+1) P'.sx P'.sW bq bwq (1+1)) < qfail
    norm_num only [one_add_one_eq_two]
    exact hprice

end
end MindFormal.A617Judgment.EpisodeFamily

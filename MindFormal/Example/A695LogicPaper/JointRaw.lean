import MindFormal.Tools.A695LogicPaper.JointCorner
import MindFormal.Example.A695LogicPaper.JointTraining
import MindFormal.Example.A652Semantic.RawCorner

set_option linter.style.header false

namespace MindFormal.A695LogicPaper
noncomputable section
open Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily PageReductions.Query
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]

/-- Finite received streams acquire different banks in one common mind,
at one common finite training and read calendar. -/
theorem joint_corner_read_raw {K : Type*} [Finite K] (k0 : K)
    (P : Parameters) (Qs : K → Generator (Fin N)) (ds : K → Fin N → ℝ)
    (hirs : ∀ k, (Qs k).Irreducible) (hds0 : ∀ k, ds k ᵥ* (Qs k).Q = 0)
    (hdss : ∀ k, ∑ i, ds k i = 1) (hdposs : ∀ k i, 0 < ds k i)
    (hg : P.activity.g < 1 / 4) (hσ : 8 * ((N : ℝ) + 1) < P.activity.σ)
    (qs : K → ℝ≥0) (hqs : ∀ k, 0 < (qs k : ℝ))
    (hcaps : ∀ k i, -(qs k : ℝ) ≤ (Qs k).Q i i)
    {γ δ rmax bq bwq qfail : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1 / 4)
    (hrmax : 0 < rmax) (hbq : 0 < bq) (hbq1 : bq < 1 / 8)
    (hbwq : 0 < bwq) (hbwq1 : bwq < 1 / 4) (hqfail : 0 < qfail) :
    ∃ Cs : (k : K) → TrainingRead (Qs k) (ds k),
      (∀ k,(Cs k).P=(Cs k0).P ∧ (Cs k).T=(Cs k0).T) ∧
      ∀ k,let C := Cs k; let Q := Qs k; let d := ds k; let q := qs k;
      C.P.activity.σ = P.activity.σ ∧ C.P.activity.g = P.activity.g ∧ C.P.rate = P.rate ∧
      C.D.U = C.P.activity.ν ∧ C.P.activity.ν⁻¹ < rmax ∧
      (1-P.activity.g)/2 < amplitude C.P C.D.U ∧ learnedCeiling C.P Q d C.D.U < 2 ∧
      C.J.M = 2 ∧ C.J.K1 = 4 ∧ C.J.X = 3/2 ∧ C.J.Lq = 1 ∧ C.J.H = 1 ∧
      C.J.bq = bq ∧ C.J.bw = bwq ∧
      (∀ i j, 0 < C.G i j) ∧
      (∀ i j, |C.G i j-bindingRow Q d (amplitude C.P C.D.U) C.P.rate i j| < γ) ∧
      C.delta < δ ∧ C.P.m*2*force (flat (N := N) C.P) C.P.activity.σ (3/2) 4 < δ ∧
      C.price q < qfail ∧ C.D.bx = C.P.activity.ν⁻¹ ∧ 1 < (C.T : ℝ) ∧
      C.D.Kw=3 ∧ C.D.X=3/2 := by
  classical
  let := Fintype.ofFinite K
  let : Nonempty K := ⟨k0⟩
  have hN : 0 < (N : ℝ) := by exact_mod_cast (NeZero.pos N)
  have hg1 : P.activity.g < 1 := by linarith
  have hAhalf : 0 < (1-P.activity.g)/2 := by linarith
  obtain ⟨ρ,hρ,hmargin⟩ := finite_positive_margin
    (fun p : K × Fin N × Fin N ↦ bindingRow (Qs p.1) (ds p.1)
      ((1-P.activity.g)/2) P.rate p.2.1 p.2.2)
    (fun p ↦ bindingRow_pos (Qs p.1) (hirs p.1) (ds p.1) (hdposs p.1)
      hAhalf P.rate_pos p.2.1 p.2.2)
  let γ' := min γ (min (ρ/2) (1/(N : ℝ)))
  have hγ' : 0 < γ' := by dsimp [γ']; positivity
  let r := min rmax (min (1/8) (1/((N : ℝ)*(9/2)+1)))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨dose,t,hdose,ht,ht1,htr,hAt,hall⟩ :=
    joint_corner Qs hirs ds hds0 hdss hdposs P.rate_pos P.activity.g_pos hg1
      P.activity.σ qs hqs hcaps hγ' (show 0 < δ/4 by positivity) hr N 3 (3/2)
  have htrmax : t < rmax := htr.trans_le (min_le_left _ _)
  have ht8 : t < 1/8 := htr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htU : t < 1/((N : ℝ)*(9/2)+1) :=
    htr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hAt0 : 0 < cornerAmplitude P.activity.σ P.activity.g t := hAhalf.trans hAt
  let P0 := finiteCorner P t ht ht1
  have hA0 : 0 < amplitude P0 t⁻¹ := by rwa [finiteCorner_amplitude]
  have hceil0 (k : K) : learnedCeiling P0 (Qs k) (ds k) t⁻¹ < 2 := by
    rw [finiteCorner_ceiling]
    exact (hall k).1
  have hcore (k : K) : populationBill P0 (Qs k) (ds k) t⁻¹ dose 3 (3/2) t < δ/4 := by
    dsimp only [populationBill]
    rw [finiteCorner_populationError]
    exact (hall k).2.1
  let bw := δ/(8*Real.exp (dose*matrixBound P0 (3/2) N))
  have hbw : 0 < bw := by dsimp [bw]; positivity
  obtain ⟨R,hR,hR1,htraining,hcont⟩ := joint_training P0 Qs ds
    (inv_pos.mpr ht).le hA0.le hdose ht hδ (by norm_num : (0 : ℝ) < 2)
    hbq hbwq hqfail hcore (fun k ↦ by linarith [hceil0 k]) qs
    (FW := force (flat (N := N) P0) P0.activity.σ (3/2) 4)
  let P' := slowParameters P0 dose R t bw hdose hR ht hbw
  let T : ℝ≥0 := ⟨R^4,by positivity⟩
  have assemble (k : K) : ∃ C : TrainingRead (Qs k) (ds k),
      C.P=P' ∧ C.T=T ∧
          C.P.activity.σ = P.activity.σ ∧ C.P.activity.g = P.activity.g ∧ C.P.rate = P.rate ∧
          C.D.U = C.P.activity.ν ∧ C.P.activity.ν⁻¹ < rmax ∧
          (1-P.activity.g)/2 < amplitude C.P C.D.U ∧ learnedCeiling C.P (Qs k) (ds k) C.D.U < 2 ∧
          C.J.M = 2 ∧ C.J.K1 = 4 ∧ C.J.X = 3/2 ∧ C.J.Lq = 1 ∧ C.J.H = 1 ∧
          C.J.bq = bq ∧ C.J.bw = bwq ∧
          (∀ i j, 0 < C.G i j) ∧
          (∀ i j, |C.G i j-bindingRow (Qs k) (ds k) (amplitude C.P C.D.U) C.P.rate i j| < γ) ∧
          C.delta < δ ∧ C.P.m*2*force (flat (N := N) C.P) C.P.activity.σ (3/2) 4 < δ ∧
          C.price (qs k) < qfail ∧ C.D.bx = C.P.activity.ν⁻¹ ∧ 1 < (C.T : ℝ) ∧
          C.D.Kw=3 ∧ C.D.X=3/2 := by
    let Q := Qs k
    let d := ds k
    have hir := hirs k
    have hd := hds0 k
    have hds := hdss k
    have hdpos := hdposs k
    let q := qs k
    have hq := hqs k
    have hcap := hcaps k
    have hceil := (hall k).1
    have hbank := (hall k).2.2
    have hceil0 := hceil0 k
    obtain ⟨herr,hrel,hprice⟩ := htraining k
    let G := learnedMatrix P' Q d t⁻¹ (R^4)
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
      have hm := (hmargin (k,i,j)).trans_le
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
    have hclear : (N : ℝ)*3*(3/2) < t⁻¹ := by
      have hh := (lt_div_iff₀ (show 0 < (N : ℝ)*(9/2)+1 by positivity)).mp htU
      rw [← one_div t]
      apply (lt_div_iff₀ ht).mpr
      nlinarith
    let D : AcquisitionCertificate P' Q d T := {
      U := t⁻¹, Kw := 3, X := 3/2, bx := t, bw := bw, z := fun _ ↦ R^3
      U_pos := inv_pos.mpr ht, Kw_pos := by norm_num, bx_pos := ht, bw_pos := hbw
      z_pos := fun _ ↦ by positivity
      amplitude_pos := hA'
      activity_cap := by change 1-P.activity.g+2*t < 3/2; linarith [P.activity.g_pos]
      quiet_cap := by norm_num
      input_clearance := hclear
      relation_cap := hrel }
    have hσ0 : 0 < 1-(N : ℝ)*4/P.activity.σ := by
      apply sub_pos.mpr
      apply (div_lt_one P.activity.σ_pos).mpr
      linarith
    have hL : rate N P.activity.σ 2 < 1 := by
      unfold rate
      apply (div_lt_one P.activity.σ_pos).mpr
      linarith
    let J : QueryCertificate P' (learnedMatrix P' Q d D.U T)
        (learnedCeiling P' Q d D.U)
        (acquisitionError P' Q d D.U T D.Kw D.X D.bx D.bw D.z) D.bx := {
      Lq := 1, H := 1, bq := bq, bw := bwq, X := 3/2, K1 := 4, M := 2
      duration_pos := by norm_num
      bq_pos := hbq, bw_pos := hbwq, K1_pos := by norm_num, M_nonneg := by norm_num
      activity_cap := by change 1-P.activity.g+2*(t+bq) < 3/2; linarith [P.activity.g_pos]
      quiet_cap := by norm_num
      cutoff := by change P.activity.g < 1/2; linarith
      blank_contract := by change (N : ℝ)*4/P.activity.σ < 1; linarith
      row_bound := hrows
      query_contract := hL
      relation_cap := by
        change learnedCeiling P0 Q d t⁻¹+
          (acquisitionError P' Q d t⁻¹ (R^4) 3 (3/2) t bw (fun _ ↦ R^3)+
            P'.m*(1+1)*force (flat (N := N) P') P'.activity.σ (3/2) 4+bwq) < 4
        change P'.m*2*force (flat (N := N) P') P'.activity.σ (3/2) 4 < δ at hcont
        nlinarith }
    let C : TrainingRead Q d := ⟨P',T,show 0 < T by exact pow_pos hR _,D,J⟩
    refine ⟨C,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,hceil0,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,hpositive,?_,herr,?_,?_⟩
    · simpa only [C,P',P0,slowParameters,retune,finiteCorner,inv_inv] using htrmax
    · change (1-P.activity.g)/2 < amplitude P0 t⁻¹
      rwa [finiteCorner_amplitude]
    · intro i j
      exact (hgap i j).trans_le (min_le_left _ _)
    · exact hcont
    · constructor
      · change min 1 (acquisitionPrice P' Q d t⁻¹ (R^4) t bw q (fun _ ↦ R^3)+
          PageReductions.Flat.tubePrice N P'.sx P'.sW bq bwq (1+1)) < qfail
        norm_num only [one_add_one_eq_two]
        exact hprice
      · constructor
        · change t = (t⁻¹)⁻¹
          rw [inv_inv]
        · exact ⟨one_lt_pow₀ hR1 (by decide),rfl,rfl⟩
  choose Cs hp ht hc using assemble
  refine ⟨Cs,fun k ↦ ⟨(hp k).trans (hp k0).symm,(ht k).trans (ht k0).symm⟩,hc⟩

end
end MindFormal.A695LogicPaper

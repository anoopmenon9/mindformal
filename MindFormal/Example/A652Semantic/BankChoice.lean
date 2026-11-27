import MindFormal.Example.A652Semantic.RawCorner
import MindFormal.Example.A652Semantic.PairRead

set_option linter.style.header false
set_option linter.style.whitespace false

/-! One finite primitive choice clears the acquisition, continued-writing,
full-pool read and whole-history raw-noise budgets simultaneously. -/
namespace MindFormal.A652Semantic
noncomputable section
open Matrix A617Judgment.Episodes A617Judgment.EpisodeFamily PageReductions.Query
open scoped BigOperators NNReal

def baseParameters : Parameters where
  activity := ⟨1,readSigma,readOffset,by norm_num,
    by norm_num [readSigma],by norm_num [readOffset,readSigma],
    by norm_num [readOffset,readSigma]⟩
  β := 1/2
  m := 1
  rate := 1
  η := 1
  τ := 1
  sx := 1
  sW := 1
  sv := 1/10^30
  β_pos := by norm_num
  β_lt_one := by norm_num
  m_pos := by norm_num
  rate_pos := by norm_num
  η_pos := by norm_num
  τ_pos := by norm_num
  sx_pos := by norm_num
  sW_pos := by norm_num
  sv_pos := by norm_num

abbrev PairTraining := TrainingRead pairedGenerator (fun _ ↦ (1/4 : ℝ))

def readError (C : PairTraining) : ℝ :=
  (3/2)*Real.exp (-C.P.activity.ν*(1-10/readSigma))+
    (30*(C.delta+C.P.m*2*force (flat (N:=4) C.P) readSigma (3/2) 4+C.J.bw)/readSigma+
      4*C.J.bq)/(1-10/readSigma)

structure BankChoice where
  C : PairTraining
  sigma : C.P.activity.σ = readSigma
  offset : C.P.activity.g = readOffset
  rate : C.P.rate = 1
  amplitudes : C.D.U = C.P.activity.ν
  training_duration : 1 < (C.T : ℝ)
  training_relation : C.D.Kw=3
  training_activity : C.D.X=3/2
  fast : 1000000000000000000000000 < C.P.activity.ν
  amplitude_lower : (3/8 : ℝ) ≤ amplitude C.P C.D.U
  amplitude_upper : amplitude C.P C.D.U ≤ 1
  row_nonnegative : ∀ i j, 0 ≤ C.G i j
  row_bound : ∀ i, ∑ j, C.G i j ≤ 2
  bank_gap : ∀ i j, |C.G i j-amplitude C.P C.D.U*pairProjection i j| ≤ 1/10000
  read_margin : readError C < readBar (amplitude C.P C.D.U)/8
  raw_budget : 16*(C.D.bx+C.J.bq) < readOffset/2
  matrix_bound : C.J.M = 2
  relation_cap : C.J.K1 = 4
  activity_cap : C.J.X = 3/2
  preparation : C.J.Lq = 1
  read_duration : C.J.H = 1
  failure : C.price 1000001 < 1/10000

theorem finite_bank_choice : Nonempty BankChoice := by
  have hq : (0:ℝ) < (1000001:ℝ≥0) := by norm_num
  obtain ⟨C,hσ,hg,hr,hU,hν,hA,hceil,hM,hK,hX,hL,hH,hbq,hbw,
      hpositive,hbank,hδ,hwrite,hprice,hbx,hTlong,htrainK,htrainX⟩ :=
    finite_corner_read_raw (N:=4) baseParameters pairedGenerator paired_irreducible
      (fun _ ↦ (1/4:ℝ)) paired_stationary (by norm_num [Fin.sum_univ_succ])
      (fun _ ↦ by norm_num)
      (by norm_num [baseParameters,readOffset,readSigma])
      (by norm_num [baseParameters,readSigma]) 1000001 hq paired_rate_cap
      (γ:=1/100000) (δ:=1/1000000000000) (rmax:=1/1000000000000000000000000)
      (bq:=1/1000000000000000) (bwq:=1/1000000000000) (qfail:=1/10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change C.P.activity.σ = readSigma at hσ
  change C.P.activity.g = readOffset at hg
  change C.P.rate = 1 at hr
  have hνfast : (1000000000000000000000000:ℝ) < C.P.activity.ν := by
    have hm := mul_lt_mul_of_pos_left hν C.P.activity.ν_pos
    rw [mul_inv_cancel₀ C.P.activity.ν_pos.ne'] at hm
    nlinarith
  have hAlow : (3/8:ℝ) ≤ amplitude C.P C.D.U := by
    change (1-readOffset)/2 < amplitude C.P C.D.U at hA
    norm_num only [readOffset,readSigma] at hA
    linarith
  have hAhigh : amplitude C.P C.D.U ≤ 1 := by
    have hfrac : C.D.U/(C.P.activity.σ+C.D.U) < 1 :=
      (div_lt_one (add_pos C.P.activity.σ_pos C.D.U_pos)).mpr
        (by linarith [C.P.activity.σ_pos])
    dsimp [amplitude]
    linarith [C.P.activity.g_pos]
  have hrows (i : Fin 4) : ∑ j, C.G i j ≤ 2 := by
    have hh := C.J.row_bound i
    rw [hM] at hh
    change (∑ j, |C.G i j|) ≤ 2 at hh
    exact (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ le_abs_self (C.G i j)).trans hh
  have hgap (i j : Fin 4) :
      |C.G i j-amplitude C.P C.D.U*pairProjection i j| ≤ 1/10000 := by
    have hb := hbank i j
    have hp := paired_resolvent_gap j i
    have hbind : bindingRow pairedGenerator (fun _ ↦ (1/4:ℝ))
        (amplitude C.P C.D.U) C.P.rate i j =
        amplitude C.P C.D.U*pairedGenerator.resolvent 1 j i := by
      rw [hr]
      dsimp [bindingRow]
      ring
    rw [hbind] at hb
    have hsym : pairProjection j i = pairProjection i j := by
      dsimp [pairProjection]
      simp only [eq_comm]
    rw [hsym] at hp
    have he := abs_sub_le (C.G i j)
      (amplitude C.P C.D.U*pairedGenerator.resolvent 1 j i)
      (amplitude C.P C.D.U*pairProjection i j)
    rw [← mul_sub,abs_mul,abs_of_nonneg C.D.amplitude_pos.le] at he
    have hm := mul_le_mul_of_nonneg_left hp.le C.D.amplitude_pos.le
    nlinarith
  have hread : readError C < readBar (amplitude C.P C.D.U)/8 := by
    have hne : (1000000000000:ℝ) ≤
        Real.exp (C.P.activity.ν*(1-10/readSigma)) := by
      have he := Real.add_one_le_exp (C.P.activity.ν*(1-10/readSigma))
      norm_num only [readSigma] at he ⊢
      linarith
    have hex : Real.exp (-C.P.activity.ν*(1-10/readSigma)) ≤ 1/1000000000000 := by
      rw [show -C.P.activity.ν*(1-10/readSigma) =
        -(C.P.activity.ν*(1-10/readSigma)) by ring, Real.exp_neg]
      simpa only [one_div] using
        (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hne
    change C.delta < 1/1000000000000 at hδ
    rw [hσ] at hwrite
    dsimp [readError,readBar]
    rw [hbq,hbw]
    norm_num only [readSigma] at *
    linarith
  have hraw : 16*(C.D.bx+C.J.bq) < readOffset/2 := by
    dsimp [readOffset,readSigma]
    linarith [hν]
  exact ⟨⟨C,hσ,hg,hr,hU,hTlong,htrainK,htrainX,hνfast,hAlow,hAhigh,
    fun i j ↦ (hpositive i j).le,hrows,hgap,hread,hraw,hM,hK,hX,hL,hH,hprice⟩⟩

end
end MindFormal.A652Semantic

import MindFormal.Example.A617Judgment.EpisodeDistractorCertificate
import MindFormal.Tools.A617Judgment.EpisodeDistractorScore
import MindFormal.Example.A617Judgment.EpisodeDistractorRestError
set_option linter.style.header false

namespace MindFormal.A617Judgment.Distractor
noncomputable section
open Matrix Episodes EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def cue : Fin 2 := singleLabel (.inl 0)
def outcome : Fin 2 := singleLabel (.inr 0)

theorem outcome_ne_cue : outcome ≠ cue := by
  intro h
  have h' := singleLabel.injective h
  cases h'

def fixedUnit (C : PaddedTrainingRead singleQ singleOccupancy) : ℝ :=
  probabilityUnit (1/2-C.P.activity.g)
    (singleTable.calibrationCoefficient (amplitude C.P C.D.U) C.P.rate) C.P.activity.σ

def nativeReadError (C : PaddedTrainingRead singleQ singleOccupancy) : ℝ :=
  C.J.X*Real.exp (-C.P.activity.ν*(1-PageReductions.Query.rate 3 C.P.activity.σ C.J.M))+
    (3*4*C.J.X*continuationMatrixError (N := 3) C.P C.delta
      (C.J.Lq+C.J.H) C.J.X C.J.K1 C.J.bw/C.P.activity.σ+4*C.J.bq)/
        (1-PageReductions.Query.rate 3 C.P.activity.σ C.J.M)

def rawReadError (C : PaddedTrainingRead singleQ singleOccupancy) : ℝ :=
  nativeReadError C+(VectorQuery.rate 3 C.P.activity.σ 2)^2/
    (1-VectorQuery.rate 3 C.P.activity.σ 2)+2*C.P.activity.g/C.P.activity.σ+
      2*2^2/C.P.activity.σ^2+C.P.activity.g

theorem quiet_score {C : PaddedTrainingRead singleQ singleOccupancy} (V : QuietMargins C) :
    1/10^14 ≤ fixedUnit C ∧ ∀ loaded : Bool,
      |exposedBank C outcome cue/((denominator loaded)^2*C.P.activity.σ)/fixedUnit C-
        (if loaded then 4/9 else 1)| ≤ 1/200 := by
  have hA : 49/100 ≤ amplitude C.P C.D.U := by
    have := V.amplitude_lower
    norm_num [tolerance] at this
    linarith
  have hA1 : amplitude C.P C.D.U ≤ 1 := by
    have hu := C.D.U_pos
    have hσ := C.P.activity.σ_pos
    have hh : C.D.U/(C.P.activity.σ+C.D.U) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    unfold amplitude
    linarith [C.P.activity.g_pos]
  have hgap := (V.bank_gap outcome cue).le
  have hforward : presentationAssociation singleTable singleLabel
      (amplitude C.P C.D.U) C.P.rate outcome cue =
      100*amplitude C.P C.D.U/10201+amplitude C.P C.D.U/1040502 := by
    change presentationAssociation singleTable singleLabel _ _
      (singleLabel (.inr (0 : Fin 1))) (singleLabel (.inl (0 : Fin 1))) = _
    rw [presentation_forward singleTable singleLabel C.P.rate_pos,V.trace_rate]
    norm_num [singleTable,Table.marginal]
    ring
  rw [hforward] at hgap
  have hgap' : |exposedBank C outcome cue-
      (100*amplitude C.P C.D.U/10201+amplitude C.P C.D.U/1040502)| ≤ 1/10^30 := by
    convert hgap using 1 ; unfold tolerance ; congr 1
  have h := single_distractor_score hA hA1 hgap'
  have hs : fixedUnit C =
      (1/2-(1/(10^30) : ℝ))*(100*amplitude C.P C.D.U/10201)/(2*10^10) := by
    simp only [fixedUnit,probabilityUnit,Table.calibrationCoefficient,V.cutoff,V.pool,
      V.trace_rate,singleTable,Fintype.card_fin,tolerance]
    ring
  simpa only [hs,V.pool,denominator] using h

theorem quiet_raw_error {C : PaddedTrainingRead singleQ singleOccupancy}
    (V : QuietMargins C) : rawReadError C ≤ 1/10^17 := by
  have hL : PageReductions.Query.rate 3 C.P.activity.σ C.J.M < 1/2 := by
    norm_num [PageReductions.Query.rate,V.pool,V.M_eq]
  have hexp : Real.exp (-C.P.activity.ν*
      (1-PageReductions.Query.rate 3 C.P.activity.σ C.J.M)) ≤ tolerance := by
    apply (Real.exp_le_exp.mpr ?_).trans V.settling_small.le
    nlinarith [C.P.activity.ν_pos]
  have hm := V.continuation_small
  have hd := V.acquisition_small
  unfold rawReadError nativeReadError continuationMatrixError
  rw [V.X_eq,V.Lq_eq,V.H_eq,V.K_eq,V.bw_eq,V.bq_eq,V.pool,V.M_eq,V.cutoff]
  norm_num only [NNReal.coe_add,NNReal.coe_one,Nat.cast_ofNat] at *
  simp only [V.pool] at hm
  norm_num [PageReductions.Query.rate,VectorQuery.rate,tolerance,V.pool,V.M_eq] at *
  nlinarith

theorem quiet_rows (C : PaddedTrainingRead singleQ singleOccupancy) (V : QuietMargins C)
    (i : Fin 2) : ∑ j, |exposedBank C i j| ≤ 2 := by
  have h := C.J.row_bound i.castSucc
  change (∑ j : Fin (2+1), |padMatrix (exposedBank C) i.castSucc j|) ≤ C.J.M at h
  rw [Fin.sum_univ_castSucc] at h
  simpa only [padMatrix_active,padMatrix_extra_column,abs_zero,add_zero,V.M_eq] using h

theorem normalized_read {C : PaddedTrainingRead singleQ singleOccupancy} (V : QuietMargins C)
    (loaded : Bool) {x : ℝ}
    (hx : |x - exposedBank C outcome cue / ((denominator loaded) ^ 2 * C.P.activity.σ)| ≤
      rawReadError C) :
    |x/fixedUnit C-(if loaded then 4/9 else 1)| ≤ 1/100 := by
  obtain ⟨hunit,hscore⟩ := quiet_score V
  have hs : 0 < fixedUnit C := lt_of_lt_of_le (by norm_num) hunit
  have hsmall : |x/fixedUnit C-
      (exposedBank C outcome cue/((denominator loaded)^2*C.P.activity.σ))/fixedUnit C| ≤
      1/1000 := by
    rw [← sub_div,abs_div,abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    have he := hx.trans (quiet_raw_error V)
    linarith
  have ht := abs_sub_le (x/fixedUnit C)
    ((exposedBank C outcome cue/((denominator loaded)^2*C.P.activity.σ))/fixedUnit C)
    (if loaded then 4/9 else 1)
  linarith [hscore loaded]

end
end MindFormal.A617Judgment.Distractor

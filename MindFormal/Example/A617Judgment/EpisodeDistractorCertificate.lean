import MindFormal.Example.A617Judgment.EpisodePaddedCornerCertificate
import MindFormal.Example.A617Judgment.EpisodeCalibrationConstruction
set_option linter.style.header false

namespace MindFormal.A617Judgment.Distractor
noncomputable section
open Matrix Episodes EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def singleTable : Table (Fin 1) (Fin 1) where
  π := fun _ ↦ 1
  P := fun _ _ ↦ 1
  a := 1
  b := 1
  π_pos := by intro _; norm_num
  π_sum := by simp
  P_nonneg := by intro _ _; norm_num
  P_sum := by intro _; simp
  a_pos := by norm_num
  b_pos := by norm_num
  coverage := by intro _; simp

def singleLabel : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv

def singleQ : Generator (Fin 2) := presentationGenerator singleTable singleLabel
def singleOccupancy : Fin 2 → ℝ := presentationOccupancy singleTable singleLabel

theorem single_cap (i : Fin 2) : -(2 : ℝ) ≤ singleQ.Q i i := by
  change -(2 : ℝ) ≤ singleTable.Q (singleLabel.symm i) (singleLabel.symm i)
  cases singleLabel.symm i <;> norm_num [Table.Q,singleTable]

def tolerance : ℝ := 1/10^30

def exposedBank (C : PaddedTrainingRead singleQ singleOccupancy) : Matrix (Fin 2) (Fin 2) ℝ :=
  learnedMatrix C.P singleQ singleOccupancy C.D.U C.T

structure QuietMargins (C : PaddedTrainingRead singleQ singleOccupancy) : Prop where
  pool : C.P.activity.σ = 10^10
  cutoff : C.P.activity.g = tolerance
  trace_rate : C.P.rate = 100
  amplitude_lower : (1-tolerance)/2 < amplitude C.P C.D.U
  M_eq : C.J.M = 2
  K_eq : C.J.K1 = 4
  X_eq : C.J.X = 3/2
  Lq_eq : C.J.Lq = 1
  H_eq : C.J.H = 1
  bq_eq : C.J.bq = tolerance
  bw_eq : C.J.bw = tolerance
  bank_positive : ∀ i j, 0 < exposedBank C i j
  bank_gap : ∀ i j,
    |exposedBank C i j-presentationAssociation singleTable singleLabel
      (amplitude C.P C.D.U) C.P.rate i j| < tolerance
  acquisition_small : C.delta < tolerance
  continuation_small : C.P.m*2*PageReductions.Query.force (flat (N := 3) C.P)
    C.P.activity.σ (3/2) 4 < tolerance
  settling_small : Real.exp (-C.P.activity.ν/2) < tolerance
  price_small : C.price 2 < 1/100

theorem finite_quiet_certificate : ∃ C : PaddedTrainingRead singleQ singleOccupancy,
    QuietMargins C := by
  have ht : 0 < tolerance := by norm_num [tolerance]
  obtain ⟨r,hr,hsettle⟩ := finite_settling_radius ht
  let P := calibrationParameters (10^10) tolerance 100 (by norm_num) ht
    (by norm_num [tolerance]) (by norm_num)
  obtain ⟨C,hσ,hg,hrate,hU,hν,hA,hceil,hM,hK,hX,hLq,hH,hbq,hbw,hpos,hgap,hδ,hm,hprice⟩ :=
    padded_finite_corner_read P singleQ (presentation_irreducible singleTable singleLabel)
      singleOccupancy (presentation_stationary singleTable singleLabel)
      (presentation_sum singleTable singleLabel) (presentation_positive singleTable singleLabel)
      (by change tolerance < 1/4; norm_num [tolerance]) (by change 8*((2 : ℝ)+2) < 10^10; norm_num)
      2 (by norm_num) single_cap ht ht (by norm_num [tolerance]) hr ht
      (by norm_num [tolerance]) ht (by norm_num [tolerance]) (by norm_num : (0 : ℝ) < 1/100)
  refine ⟨C,⟨hσ,hg,hrate,hA,hM,hK,hX,hLq,hH,hbq,hbw,?_,?_,hδ,hm,?_,hprice⟩⟩
  · intro i j
    simpa [PaddedTrainingRead.G,exposedBank,padMatrix,padVector] using hpos i j
  · intro i j
    simpa only [PaddedTrainingRead.G,exposedBank,padMatrix,padVector,
      Fin.lastCases_castSucc,presentationAssociation,bindingRow,singleQ,singleOccupancy]
      using hgap i j
  · exact hsettle _ C.P.activity.ν_pos hν

end
end MindFormal.A617Judgment.Distractor

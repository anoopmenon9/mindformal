import MindFormal.Example.A617Judgment.EpisodeFiniteCalibration
import MindFormal.Tools.A617Judgment.EpisodeBinary
set_option linter.style.header false

/-! NC3's truthful but selective reporting world. H is always true,
whereas its port is presented only when C is false. The acquired native
read consequently reverses the physical inclusion probability order. -/
namespace MindFormal.A617Judgment.Specificity
noncomputable section
open Set MeasureTheory Matrix Episodes EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
local instance : DecidableEq (Fin 2) := Classical.decEq _

def table : Table (Fin 2) (Fin 2) := binaryTable (3/4) 1 1
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
abbrev Q : Generator (Fin 4) := presentationGenerator table binaryLabel
abbrev d : Fin 4 → ℝ := presentationOccupancy table binaryLabel

theorem cap (i : Fin 4) : -(1 : ℝ) ≤ Q.Q i i := by
  change -(1 : ℝ) ≤ table.generator.Q (binaryLabel.symm i) (binaryLabel.symm i)
  cases binaryLabel.symm i <;> simp [Table.generator,Table.Q,table,binaryTable]

def specific : Set (Fin 2) := {0}
def general : Set (Fin 2) := Set.univ
def report (h : Fin 2) : Set (Fin 2) := if h=0 then specific else general
def physicalProbability (A : Finset (Fin 2)) : ℝ := ∑ h ∈ A, table.P 0 h

theorem truthful (h : Fin 2) : h ∈ report h := by
  fin_cases h <;> simp [report,specific,general]

theorem interpretation : specific ⊆ general ∧
    physicalProbability {0} = 3/4 ∧ physicalProbability Finset.univ = 1 := by
  refine ⟨Set.subset_univ _,?_,?_⟩
  · norm_num [physicalProbability,table,binaryTable]
  · exact table.P_sum 0

variable {Ω : Type*} [MeasurableSpace Ω]

def NativeCertificate (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1 (Q.markLaw 1 (by norm_num) cap)) (qfail : ℝ) : Prop :=
  ∃ C : TrainingRead Q d, ∃ K : ℕ, ∃ hTK : (C.T : ℝ) < K,
    let H0 := C.T+C.J.Lq+C.J.H
    let s := calibrationUnit table (label := binaryLabel) C
    let W := programWorld C.P B 1 (Q.markLaw 1 (by norm_num) cap) clock
      C.D.U_pos.le C.J.Lq (show 0 < (C.T : ℝ) from C.T_pos) hTK 0 (binaryLabel (.inl 0))
    let X := experimentWorld C.P B hB H0 W
    0 < s ∧ ∃ S : Set Ω, MeasurableSet S ∧ 1-qfail ≤ B.μ.real S ∧
      ∀ ω ∈ S, X.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
          |mindRelation ((X.supportHistory ω).state t) i j-learnedMatrix C.P Q d C.D.U t i j| ≤
            C.delta) ∧
        (∀ t ∈ Icc (0 : ℝ) (C.T+C.J.Lq+C.J.H), ∀ i,
          0 ≤ mindActivity ((X.supportHistory ω).state t) i ∧
            mindActivity ((X.supportHistory ω).state t) i ≤ C.J.X) ∧
        |mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H)) (binaryLabel (.inr 0))/s-
          3/4| < 1/8 ∧
        |mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H)) (binaryLabel (.inr 1))/s-
          1/4| < 1/8 ∧
        mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H)) (binaryLabel (.inr 1))/s+
          1/4 < mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H))
            (binaryLabel (.inr 0))/s

theorem native_specificity (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1 (Q.markLaw 1 (by norm_num) cap))
    {qfail : ℝ} (hqfail : 0 < qfail) : NativeCertificate B hB clock qfail := by
  obtain ⟨C,K,hTK,hs,hqueries⟩ := finite_native_calibration B hB table binaryLabel
    (binaryTable_balanced (3/4) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    1 (by norm_num) cap clock (by norm_num : (0 : ℝ) < 1/4) hqfail 0
  obtain ⟨S,hS,hp,hpoint⟩ := hqueries 0
  refine ⟨C,K,hTK,hs,S,hS,hp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,hrow,hact,hread,_⟩ := hpoint ω hω
  have hC := hread 0
  have hH := hread 1
  have hpc : table.P 0 0 = 3/4 := by norm_num [table,binaryTable]
  have hph : table.P 0 1 = 1/4 := by norm_num [table,binaryTable]
  rw [hpc] at hC
  rw [hph] at hH
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hC hH
  refine ⟨hg,hsimple,hrow,hact,hC,hH,?_⟩
  have compare {x y : ℝ} (hx : |x-3/4| < 1/8) (hy : |y-1/4| < 1/8) :
      y+1/4 < x := by
    have hc := (abs_lt.mp hx).1
    have hh := (abs_lt.mp hy).2
    linarith
  exact compare hC hH

end
end MindFormal.A617Judgment.Specificity

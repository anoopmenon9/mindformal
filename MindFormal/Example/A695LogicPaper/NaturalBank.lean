import MindFormal.Example.A695LogicPaper.WideChoice
import MindFormal.Example.A695LogicPaper.GroupParameters
import MindFormal.Tools.A695LogicPaper.StarEpisodes
import MindFormal.Tools.A695LogicPaper.NaturalTables

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

def sigma : ℝ := 10^16
def cutoff : ℝ := 1/sigma^2
def precision : ℝ := 1/10^12
def readGoal : ℝ := 1/10^27
def fastGoal : ℝ := 1/10^60
def clearance : ℝ := 1/10^24

/-- A received-stream acquisition bank, selected before the whole physical
presentation battery. The read error is calculated for three retained
copies, including every continuing write and the original drivers. -/
structure Bank (Q : Generator (Fin 4)) (d : Fin 4 → ℝ) (q : ℝ≥0) (allow : ℝ) where
  C : TrainingRead Q d
  sigma_eq : C.P.activity.σ=sigma
  cutoff_eq : C.P.activity.g=cutoff
  rate_eq : C.P.rate=1
  input_rate : C.D.U=C.P.activity.ν
  fast : C.P.activity.ν⁻¹ < fastGoal
  amplitude_low : (3/8:ℝ) ≤ amplitude C.P C.D.U
  amplitude_high : amplitude C.P C.D.U ≤ 1
  ceiling : learnedCeiling C.P Q d C.D.U < 2
  positive : ∀ i j,0 < C.G i j
  acquired : ∀ i j,
    |C.G i j-bindingRow Q d (amplitude C.P C.D.U) C.P.rate i j| < precision
  read_error : WideRead.error C < readGoal
  raw : C.D.bx+C.J.bq < 1/5120
  price : C.price q < allow
  query_M : C.J.M=2
  query_K : C.J.K1=4
  query_X : C.J.X=3/2
  blank : C.J.Lq=1
  duration : C.J.H=1
  training_time : 1 < (C.T:ℝ)
  training_K : C.D.Kw=3
  wide : learnedCeiling C.P Q d C.D.U+C.delta+
    C.P.m*(C.J.Lq+C.J.H)*PageReductions.Query.force (flat (N := 4) C.P)
      (4*C.P.activity.σ) C.J.X C.J.K1+C.J.bw < C.J.K1

theorem bank_exists (Q : Generator (Fin 4)) (hir : Q.Irreducible)
    (d : Fin 4 → ℝ) (hd : d ᵥ* Q.Q=0) (hds : ∑ i,d i=1) (hdpos : ∀ i,0 < d i)
    (q : ℝ≥0) (hq : 0 < (q:ℝ)) (hcap : ∀ i,-(q:ℝ) ≤ Q.Q i i)
    {allow : ℝ} (hallow : 0 < allow) : Nonempty (Bank Q d q allow) := by
  let P := Grouped.baseParameters sigma cutoff (by norm_num [sigma])
    (by norm_num [cutoff,sigma]) (by norm_num [cutoff,sigma])
  obtain ⟨C,hσ,hg,hrate,hU,hν,hA,hceil,hpositive,hgap,hread,hraw,hprice,
    hM,hK,hX,hLq,hH,_,hT,hKw,_,hwide⟩ :=
    WideRead.finite_choice P Q hir d hd hds hdpos
      (by norm_num [P,Grouped.baseParameters,cutoff,sigma])
      (by norm_num [P,Grouped.baseParameters,sigma]) q hq hcap
      (by norm_num [precision] : 0 < precision)
      (by norm_num [readGoal] : 0 < readGoal)
      (by norm_num [fastGoal] : 0 < fastGoal)
      (by norm_num : (0:ℝ) < 1/5120) hallow
  have hAlow : (3/8:ℝ) ≤ amplitude C.P C.D.U := by
    have hh : (3/8:ℝ) < (1-P.activity.g)/2 := by
      norm_num [P,Grouped.baseParameters,cutoff,sigma]
    linarith
  have hAhigh : amplitude C.P C.D.U ≤ 1 := by
    have hden : 0 < C.P.activity.σ+C.D.U := add_pos C.P.activity.σ_pos C.D.U_pos
    have hh : C.D.U/(C.P.activity.σ+C.D.U) ≤ 1 :=
      (div_le_one hden).mpr (by linarith [C.P.activity.σ_pos])
    unfold amplitude
    linarith [C.P.activity.g_pos]
  exact ⟨⟨C,hσ,hg,hrate,hU,hν,hAlow,hAhigh,hceil,hpositive,hgap,hread,hraw,hprice,
    hM,hK,hX,hLq,hH,hT,hKw,hwide⟩⟩

namespace Bank
variable {Q : Generator (Fin 4)} {d : Fin 4 → ℝ} {q : ℝ≥0} {allow : ℝ}
    (A : Bank Q d q allow)

def scale : ℝ := amplitude A.C.P A.C.D.U

theorem scale_pos : 0 < A.scale := lt_of_lt_of_le (by norm_num) A.amplitude_low

theorem row_bound (i : Fin 4) : ∑ j,|A.C.G i j| ≤ 2 := by
  simpa only [TrainingRead.G,A.query_M] using A.C.J.row_bound i

theorem fast_teaching : A.C.P.activity.ν⁻¹ < 1/(1024*((4:ℝ)+1)^3) := by
  exact A.fast.trans_le (by norm_num [fastGoal])

end Bank
end
end MindFormal.A695LogicPaper.Natural

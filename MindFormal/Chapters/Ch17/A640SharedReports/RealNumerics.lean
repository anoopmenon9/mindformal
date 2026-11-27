import MindTag
import MindFormal.Tools.A640SharedReports.RealNumerics

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

/-- Perfect fixed-channel same-kind copies saturate after the first
retained report in the actual real posterior-variance model. The no-report
variance remains one. No native channel is assigned independent errors. -/
@[clause "19.28" 57]
theorem result_19_28_57_real_L642 :
    (∀ m:ℕ,0 < m → binomialVariance 0 m=0) ∧ binomialVariance 0 0=1 := by
  refine ⟨fun m hm ↦ ?_,binomial_zero 0⟩
  have hc:=congrArg (fun q:ℚ ↦ (q:ℝ)) (perfect_same_kind.1 m hm)
  simpa only [variance_cast,Rat.cast_zero] using hc

/-- Three independent 10% observations strictly improve the real attained
posterior variance over one observation of the same private sign. -/
@[clause "19.28" 58]
theorem result_19_28_58_real_L642 :
    binomialVariance (1/10) 3<binomialVariance (1/10) 1 := by
  have hc: (varianceQ (1/10) 3:ℝ)<(varianceQ (1/10) 1:ℝ):=
    Rat.cast_lt.mpr imperfect_copies_improve
  simpa only [variance_cast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hc

/-- All five numerical comparisons concern real squared loss for the
independent 10% channel, not merely rational expressions. H: the declared
fixed channel and posterior execution with zero communication cost. Steps:
none. C: exhaustive real minimizing compositions and certified six-place
rounding, together with the binding to actual four-state conditional risk.
Every count record and both task factors remain in the risk instrument. -/
@[clause "19.28" 59]
theorem result_19_28_59_real_L642 :
    RealGroupTable 2 {1} 81900 138720 ∧ RealGroupTable 3 {1,2} 67500 131325 ∧
    RealGroupTable 4 {2} 51866 128952 ∧ RealGroupTable 5 {2,3} 38700 126937 ∧
    RealGroupTable 6 {3} 24659 126225 ∧
    ∀ N k:ℕ,
      let w:=fun i:Fin (k+1) ↦ countMass (1/10) k i
      let z:=fun j:Fin (N-k+1) ↦ countMass (1/10) (N-k) j
      let u:=fun i:Fin (k+1) ↦ countPosterior (1/10) k i
      let v:=fun j:Fin (N-k+1) ↦ countPosterior (1/10) (N-k) j
      finiteRisk w z u v (1/4) (1/4) (1/4) (1/4)
        (fun i j ↦ posteriorTask (1/4) (1/4) (1/4) (1/4) (u i) (v j))=
        conjunctionRisk N k :=
  ⟨table_cast group_table_2,table_cast group_table_3,table_cast group_table_4,
    table_cast group_table_5,table_cast group_table_6,conjunction_is_channel_risk⟩

end
end MindFormal.A640SharedReports

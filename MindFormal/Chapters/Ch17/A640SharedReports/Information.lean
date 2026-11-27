import MindTag
import MindFormal.Tools.A640SharedReports.Binomial
import MindFormal.Tools.A640SharedReports.Numerics
import MindFormal.Tools.A640SharedReports.Composition
import MindFormal.Tools.BinaryInformation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- KM1.10. P: the expressly independent, fixed calibrated comparison
channel for m retained reports of a fair sign, with count likelihoods A,B.
H: flip probability in [0,1/2). Steps: none. C: normalized count masses,
the Bayes posterior (A-B)/(A+B), exact expected posterior variance (zero
mass cells contribute zero), its attained minimum, and v0=1. This channel
is an analyst comparison and is not imposed on the native acquired pair. -/
@[clause "19.28" 28]
theorem result_19_28_28_L642 {ρ:ℝ} (hρ:ρ∈Ico (0:ℝ) (1/2)) (m:ℕ) :
    ((∑ j∈Finset.range (m+1),likelihoodPlus ρ m j)=1 ∧
      (∑ j∈Finset.range (m+1),likelihoodMinus ρ m j)=1) ∧
    ((∀ j,0 ≤ countMass ρ m j) ∧
      (∑ j∈Finset.range (m+1),countMass ρ m j)=1) ∧
    (∀ j,countPosterior ρ m j=
      (likelihoodPlus ρ m j-likelihoodMinus ρ m j)/
        (likelihoodPlus ρ m j+likelihoodMinus ρ m j)) ∧
    (∀ f:ℕ→ℝ,
      (∑ j∈Finset.range (m+1),
        (likelihoodPlus ρ m j*(1-f j)^2+likelihoodMinus ρ m j*(-1-f j)^2)/2)=
          binomialVariance ρ m+
            ∑ j∈Finset.range (m+1),countMass ρ m j*(f j-countPosterior ρ m j)^2) ∧
    ((∀ f:ℕ→ℝ,binomialVariance ρ m ≤
      ∑ j∈Finset.range (m+1),
        (likelihoodPlus ρ m j*(1-f j)^2+likelihoodMinus ρ m j*(-1-f j)^2)/2) ∧
      (∑ j∈Finset.range (m+1),
        (likelihoodPlus ρ m j*(1-countPosterior ρ m j)^2+
          likelihoodMinus ρ m j*(-1-countPosterior ρ m j)^2)/2)=binomialVariance ρ m) ∧
    binomialVariance ρ 0=1 := by
  have hr:ρ∈Icc (0:ℝ) 1:=⟨hρ.1,by linarith [hρ.2]⟩
  exact ⟨likelihood_sum ρ m,count_mass_probability hr m,fun _ ↦ rfl,
    binomial_projection hr m,binomial_optimum hr m,binomial_zero ρ⟩

/-- KM1.11. P: complete squared loss plus separately declared task cost.
H: the two calibrated group variances and each actual execution distance.
Steps: none. C: helps/ties/loses are exactly the complete information
reduction versus changed actual execution-plus-cost tests. -/
@[clause "19.28" 31]
theorem result_19_28_31_L642 (a b c v w v' w' D C D' C':ℝ) :
    (groupRisk a b c v' w' D' C'<groupRisk a b c v w D C ↔
      missingRisk a b c v w-missingRisk a b c v' w'>D'+C'-D-C) ∧
    (groupRisk a b c v' w' D' C'=groupRisk a b c v w D C ↔
      missingRisk a b c v w-missingRisk a b c v' w'=D'+C'-D-C) ∧
    (groupRisk a b c v w D C<groupRisk a b c v' w' D' C' ↔
      missingRisk a b c v w-missingRisk a b c v' w'<D'+C'-D-C) :=
  composition_compare a b c v w v' w' D C D' C'

/-- KM1.11 A increment, with both complete channel variances. The
nonnegative drop of an actually enlarged retained record follows separately
from the projection theorem; the identity retains any declared rates. -/
@[clause "19.28" 32]
theorem result_19_28_32_L642 (a b c v w d:ℝ) :
    missingRisk a b c v w-missingRisk a b c (v-d) w=d*(a^2+c^2*(1-w)) :=
  increment_A a b c v w d

/-- KM1.11 B increment, without replacing independent copies by new
private dimensions or assuming that every extra report is useful. -/
@[clause "19.28" 33]
theorem result_19_28_33_L642 (a b c v w d:ℝ) :
    missingRisk a b c v w-missingRisk a b c v (w-d)=d*(b^2+c^2*(1-v)) :=
  increment_B a b c v w d

/-- KM1.11 replacement. C: the exact discrete increment includes the
negative cross term; no derivative in the proportion is substituted. -/
@[clause "19.28" 34]
theorem result_19_28_34_L642 (a b c v w d e:ℝ) :
    missingRisk a b c v w-missingRisk a b c (v-d) (w+e)=
      d*(a^2+c^2*(1-w))-e*(b^2+c^2*(1-v))-c^2*d*e :=
  replacement_increment a b c v w d e

/-- KM1.11 usefulness. P/H: the full information, execution and cost
comparison. Steps: none. C: an added report helps exactly if its reduction
strictly exceeds its additional execution and communication charge. -/
@[clause "19.28" 35]
theorem result_19_28_35_L642 (a b c v w d D C D' C':ℝ) :
    groupRisk a b c (v-d) w D' C'<groupRisk a b c v w D C ↔
      D'+C'-D-C<d*(a^2+c^2*(1-w)) := extra_useful a b c v w d D C D' C'

/-- Perfect calibrated copies saturate at the first report; the no-report
variance is one. These are finite rational exact posterior variances. -/
@[clause "19.28" 57]
theorem result_19_28_57_L642 : (∀ m:ℕ, 0 < m → varianceQ 0 m=0) ∧ varianceQ 0 0=1 :=
  perfect_same_kind

/-- Independent imperfect same-kind copies can strictly improve precision
for the same single private sign (one description dimension). At the fixed
10% channel three copies have lower posterior variance than one. -/
@[clause "19.28" 58]
theorem result_19_28_58_L642 : varianceQ (1/10) 3<varianceQ (1/10) 1 :=
  imperfect_copies_improve

/-- KM1.10's five complete finite enumerations for conjunction, independent
10% flips, exact posterior execution and zero cost. H: this declared
comparison only. Steps: none. C: every minimizing composition and both
risks, evaluated exactly in Q with proved half-unit-at-six-decimals rounding.
No nearly noiseless native channel or all-N balance theorem is inferred. -/
@[clause "19.28" 59]
theorem result_19_28_59_L642 :
    GroupTable 2 {1} 81900 138720 ∧ GroupTable 3 {1,2} 67500 131325 ∧
    GroupTable 4 {2} 51866 128952 ∧ GroupTable 5 {2,3} 38700 126937 ∧
    GroupTable 6 {3} 24659 126225 :=
  ⟨group_table_2,group_table_3,group_table_4,group_table_5,group_table_6⟩

/-- P: the complete received-record laws conditional on either class of a
balanced binary diagnostic. H: those actual laws are identical. Steps: none.
C: every measurable binary rule has error exactly one half, attained by a
constant rule, and every positive-mass record event keeps posterior one half.
Message count and acquisition are not substituted for information. -/
@[clause "19.28" 70]
theorem result_19_28_70_L642 {R:Type*} [MeasurableSpace R]
    (law0 law1:Measure R) [IsProbabilityMeasure law0] [IsProbabilityMeasure law1]
    (equal:law0=law1) :
    (∀ D:Set R,MeasurableSet D→Page.binaryRisk law0 law1 D=1/2) ∧
    Page.binaryRisk law0 law1 ∅=1/2 ∧
    (∀ D:Set R,0<law0.real D→
      (law1.real D/2)/(law0.real D/2+law1.real D/2)=1/2) := by
  refine ⟨?_,?_,?_⟩
  · intro D hD
    have h0:=probReal_add_probReal_compl (μ:=law0) hD
    have h1:=probReal_add_probReal_compl (μ:=law1) hD
    have h:=congrArg₂ (fun x y:ℝ ↦ x+y) h0 h1
    rw [←equal] at h
    unfold Page.binaryRisk
    rw [←equal]
    linarith
  · simp [Page.binaryRisk]
  · intro D hD
    rw [←equal]
    field_simp
    ring

end
end MindFormal.A640SharedReports

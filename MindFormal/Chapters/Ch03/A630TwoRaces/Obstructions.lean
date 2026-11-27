import MindFormal.Example.A630TwoRaces.NormalizationObstruction
import MindFormal.Example.A630TwoRaces.ResponseObstruction
import MindFormal.Tools.A630TwoRaces.Quotient
import MindTag
set_option linter.style.header false
namespace MindFormal.A630TwoRaces
noncomputable section
open scoped BigOperators

/-- 03.20.46. P: the full ReLU normalization pool at fixed non-activity
arguments; A contains all other fixed raw-input contributions, and W is the
entire k-th relation column. H: every raw input and target i is positive.
C: the derivative of the actual rectified target is the printed quotient,
including the sum of every row's relation into the common denominator. -/
@[clause "03.20" 46]
theorem result_03_20_46_L633 {C : Type*} [Fintype C] (A W : C → ℝ)
    (σ g x : ℝ) (i : C) (hσ : 0 < σ) (hraw : ∀ l, 0 < A l + W l * x)
    (htarget : g < (A i + W i * x) / (σ + ∑ l, (A l + W l * x))) :
    HasDerivAt (fun y ↦ max ((max (A i + W i * y) 0) /
      (σ + ∑ l, max (A l + W l * y) 0) - g) 0)
      (((σ + ∑ l, (A l + W l * x)) * W i -
        (A i + W i * x) * (∑ l, W l)) / (σ + ∑ l, (A l + W l * x)) ^ 2) x :=
  positive_share_derivative A W σ g x i hσ hraw htarget

/-- 03.20.47. P: an entirely admitted positive-noise mind. H: the relation
matrix is nonnegative. C: increasing only the rival activity, keeping this
content's activity and every other state argument fixed, strictly reduces
its actual I drift. Thus that nonnegative matrix is not sufficient for a
cooperative normalized activity field. -/
@[clause "03.20" 47]
theorem result_03_20_47_L633 {e : ℝ} (he : 0 < e) :
    let I := routeChainRational.toInstance routeChainRational_admissible e
    InstanceAdmission I ∧
      (∀ i j, 0 ≤ mindRelation (competitionState 1) i j) ∧
      (∀ i j, mindRelation (competitionState 1) i j =
        mindRelation (competitionState 2) i j) ∧
      (∀ i, mindActivity (competitionState 1) i ≤ mindActivity (competitionState 2) i) ∧
      mindActivity (competitionState 1) 0 = mindActivity (competitionState 2) 0 ∧
      PhysicalMindState (competitionState 1) ∧ PhysicalMindState (competitionState 2) ∧
      assembledDrift I.drift (fun i ↦ if i = 0 then 1 else 0) 0
        (competitionState 2) (.inr (.inl 0)) <
      assembledDrift I.drift (fun i ↦ if i = 0 then 1 else 0) 0
        (competitionState 1) (.inr (.inl 0)) := noncooperative_normalization he

/-- 03.20.57. P: a full admitted mind with a magnitude-sensitive bounded
drive and an aversive output weight. H: all loading rows have positive
noise size and all other state/read arguments are fixed. C: increasing the
aversive element strictly raises drive and strictly lowers the aligned
action read. This is an existence statement, not a universal path order. -/
@[clause "03.20" 57]
theorem result_03_20_57_L633 {e : ℝ} (he : 0 < e) :
    InstanceAdmission (aversiveMind e) ∧
      (aversiveMind e).drive (1/8) 0 (fun _ _ ↦ (1/8 : ℝ)) <
        (aversiveMind e).drive (1/8) 0 (fun _ _ ↦ (1/4 : ℝ)) ∧
      (aversiveMind e).reads.output ⟨((1/2 : ℝ), fun _ _ ↦ (1/4 : ℝ)), by norm_num⟩ <
        (aversiveMind e).reads.output ⟨((1/2 : ℝ), fun _ _ ↦ (1/8 : ℝ)), by norm_num⟩ :=
  aversive_tradeoff he

end
end MindFormal.A630TwoRaces

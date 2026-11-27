import MindFormal.Chapters.Ch12.CalibrationScale.Activity
import MindFormal.Chapters.Ch12.CalibrationScale.Comparison
import MindFormal.Chapters.Ch12.CalibrationScale.Scale
import MindFormal.Chapters.Ch12.NativeExpectationRepair.Calibration
import MindTag
set_option linter.style.header false

/-! L525: three complete conditional calibration/scale clauses. The
instantaneous activity instrument, settled support comparison, and external
one-unit diagnostic have separate, explicit hypotheses. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory CalibrationScale
open scoped BigOperators

/-- 15.17.1; L525, authorized never-confirmed restatement by L544.
P: an arbitrary given complete physical/native experiment on its original
Brownian ground, with unrestricted original J (in particular countable J),
member a, measurable disjoint exhaustive outcome events, positive evidence,
and one prescribed chi>0. E: the same-path activity read x/chi, at each
actual time, equals its conditional objective probability iff x=chi*p;
the full instantaneous activity-minus-target residual includes every input,
writer, returned input, focus pulse, complete pool and clipping. The
simultaneous iff and probability-unit-mass iff are derived; the latter is
on the experiment's full physical event. No calibration, stationary law,
selected-support normalization or change of units is assumed. U: none.
This widens only the never-confirmed tag; .2/.3 retain their original bytes. -/
@[clause "15.17" 1]
theorem result_15_17_1_L525 {Ω A J D : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype A] [Fintype D] {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration NNReal mΩ}
    {B : J → NNReal → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : GroupsWorld.CompleteExperiment (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) hB) (a : A) {χ : ℝ} (hχ : 0 < χ)
    (label : D → Fin (N a)) (F : InterpretedEvents μ D) :
    NativeExpectationRepair.ActivityConclusions E a χ label F :=
  NativeExpectationRepair.activity_conclusions E a hχ label F

/-- 15.17.2; L525. P: a labelled noise-free settled comparison x=T for one
complete catalogue A+B, positive named probabilities of total one, chi>0,
nonnegative transformed supports and cutoff, actual unreported load
L=sigma+sum_B Z>0, and chi+|A|g<1. E: CompleteSettledConclusions computes
the unique benchmark with that actual load, proves the full clipped residual,
its active simplification and signed tests, and all calibrated iff every
named support residual vanishes. Its read and pool identities connect the
positive-atom solve to the complete settled activity. A zero-probability
atom is calibrated iff its share is <=g; its support remains in B's load.
The recurrent expansion includes deltaW*x, W*deltax and their cross term;
the actual transform and every transformed-support change enter the pool.
This conditional comparison asserts no acquisition. U: none. -/
@[clause "15.17" 2]
theorem result_15_17_2_L525 {A B : Type*} [Fintype A] [Fintype B]
    {χ g σ : ℝ} (hχ : 0 < χ) (hg : 0 ≤ g) (p : A → ℝ) (Z x : A ⊕ B → ℝ)
    (hp : ∑ a, p a = 1) (hpos : ∀ a, 0 < p a) (hZ : ∀ i, 0 ≤ Z i)
    (hL : 0 < σ + ∑ b, Z (.inr b)) (hcap : χ + (Fintype.card A : ℝ) * g < 1)
    (hsettled : ∀ i, x i = normalizedTarget σ g Z i) :
    CompleteSettledConclusions χ g σ p Z x :=
  complete_settled_conclusions hχ hg p Z x hp hpos hZ hL hcap hsettled

/-- 15.17.3; L525. P: any specified finite battery of nonnegative activities
X and targets p; one reciprocal activity unit rho>0 for the entire battery.
E: ScaleConclusions proves the infimum of max_b |rho*X_b-p_b| is
sharpError=max(zeroBound,pairBound), where zeroBound is max_{X_b=0} p_b
and pairBound is max_{X_b+X_c>0} |X_c*p_b-X_b*p_c|/(X_b+X_c).
Each finite maximum adjoins zero. The positive-activity closed intervals,
zero-activity constraints and nonnegative half-line intersect exactly at
the pairwise criterion. A nonnegative optimizer exists and strictly positive
units approach it; either a positive optimizer attains it or every closed
optimizer is zero and every positive unit has strictly larger error.
Empty batteries, all-zero activities and targets, and zero individual binary
activities are included. The binary optimum is chi=X1+X2 with error
|X1/(X1+X2)-p|, for p in [0,1]. This is an external diagnostic; neither
native weights nor the activity-read instrument are refitted. U: none. -/
@[clause "15.17" 3]
theorem result_15_17_3_L525 {B : Type*} [Fintype B] (X p : B → ℝ)
    (hX : ∀ b, 0 ≤ X b) (hp : ∀ b, 0 ≤ p b) : ScaleConclusions X p :=
  scale_conclusions X p hX hp

end
end MindFormal

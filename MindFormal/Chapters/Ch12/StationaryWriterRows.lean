import MindFormal.Chapters.Ch12.StationaryWriterRows.Differential
import MindFormal.Chapters.Ch12.NativeExpectationRepair.Reference
import MindTag
set_option linter.style.header false

/-! L532. Complete supplied-statistics writer clauses. The two general
stationary writer keys 15.9.20 and 15.14.16 remain untagged: their exact
native localization-to-L1 expectation leaf is documented and a sufficient
along-run L2 bridge is proved in StationaryWriterRows/Innovation.lean. -/
namespace MindFormal
noncomputable section
open StationaryWriterRows MeasureTheory WithLp
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 15.16.1; L532. P: an admitted StateExperiment with its complete actual
training process, an existing stationary row regime with the printed finite
product moments, stationary full drift and integrable martingale means.
E: BalanceConclusions gives U1's exact timed row integral with its own
innovation at every path/time and all senders including self, then derives
U2 from the native stationary equation. nativeRow and RowData.G/f/d/h/Kcor/
Kbind retain M inside every expectation, changing W and both centered
correlations. Range membership and the full affine kernel coset hold also
when singular; the inverse solves only the row balance at supplied moments.
The augmented stream, clocks, values, attention and actual returns remain in
supportHistory. No stationary existence, convergence, independence or
stationary-process uniqueness is asserted. U: none. -/
@[clause "15.16" 1]
theorem result_15_16_1_L532 (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) : BalanceConclusions E t i :=
  complete_balance E t i H

/-- 15.16.3; L532. P: the same printed existing stationary/martingale
regime and any proposed complete row. E: ResidualConclusions expands the
full U3 residual with both K terms, proves A(mean-proposed)=b and zero iff
the proposed row is compatible. For a bijective supplied A it proves the
inverse residual identity and zero iff proposed=mean. No such row identity
is asserted when singular: compatible rows can differ by ker A. Meeting
this coefficient condition is not a calibration assertion. U: none. -/
@[clause "15.16" 3]
theorem result_15_16_3_L532 (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) (proposed : Fin N → ℝ) :
    ResidualConclusions E i proposed := complete_residual E t i H proposed

/-- 15.16.4; L532. P: the printed stationary/martingale regime, arbitrary
proposed row and bijectivity of the actual supplied row matrix. E: the
Euclidean realization of that same A gives both U3 distance bounds with
its actual singularValues 0 and singularValues(dim-1), with equality in
both actual extreme right singular-vector directions. The proof obtains
these from the orthonormal eigenbasis of A* A, not assumed norm constants.
Zero residual is included. A receiver i:Fin N forces positive finite
dimension; zero_dimension proves the separate vacuous zero-dimensional
case without inventing unit singular vectors. Gain may be random; the
fixed-gain trace argument is not an invertibility premise. U: none. -/
@[clause "15.16" 4]
theorem result_15_16_4_L532 (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) (proposed : Fin N → ℝ)
    (hA : Function.Bijective (nativeA E i)) :
    let R := nativeRow E i
    let μ := E.ground.μ
    let A := euclideanRow (nativeA E i)
    let error := toLp 2 (R.mean μ - proposed)
    let residual := toLp 2 (nativeRHS E i - nativeA E i proposed)
    ‖residual‖ / A.singularValues 0 ≤ ‖error‖ ∧
      ‖error‖ ≤ ‖residual‖ / A.singularValues
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) ∧
      (residual = 0 ↔ error = 0) ∧
      (∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧
        ‖A v‖ / A.singularValues 0 = ‖v‖) ∧
      (∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧
        ‖v‖ = ‖A v‖ / A.singularValues
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1)) :=
  native_sharp_norm E t i H proposed hA

/-- 15.16.5; L544 restatement of the never-confirmed L532 declaration.
P: an arbitrary given complete native history on its original Brownian
ground, including the countable-source class. A compatible constant
noise-free reference is tested, never asserted to exist. Activity uses
only the printed integrable stationary, full-drift and martingale-mean
holds; the actual normal push is integrable and retained. Regression is
the separately stipulated fixed-profile full-rank comparison.
E: ReferenceClaims derives actual target/trace identities, the positive
complete row formula, the undivided inactive row condition and every III
value element/horizon with its own eta and nonlinear vector response.
Activity keeps the mean normal-push rate, and the product identity keeps
cue entry/exit flux. The endogenous self predictor gives U/X, other
coefficients zero and zero error on every presentation; all four positive
cue/outcome atoms imply full rank and the positive gain-weighted Gram.
Focus, release clocks, memory, return receipts and all original innovations
remain in E. Coefficient balance neither constructs a persistent reference
nor identifies a prepared-query law; beta=0 is only the regression boundary
diagnostic. U: none. -/
@[clause "15.16" 5]
theorem result_15_16_5_L532 {Agent J₀ : Type*} [Fintype Agent]
    {Ns ns : Agent → ℕ} {Vs Ls : Agent → Type*}
    [∀ a, Fintype (Vs a)] [∀ a, Fintype (Ls a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration NNReal (inferInstance : MeasurableSpace Ω)}
    {B : J₀ → NNReal → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : GroupsWorld.CompleteExperiment (A := Agent) (N := Ns) (n := ns)
      (V := Vs) (Λ := Ls) hB) : NativeExpectationRepair.ReferenceClaims E :=
  NativeExpectationRepair.complete_reference E

/-- 15.16.6; L532. P: the printed existing stationary/martingale regime;
fixed-statistics differentiation requires invertible A, correction-row
comparison also invertible G. A total differential has a differentiable
family of balances near the point. E: DifferentialConclusions proves the
derivative of the inverse-solution curve at fixed full moments, the exact
correction-row difference, and the product-rule total differential with
moving G,d,F=f-Kcor,H=h-Kbind,beta retained. Signed instantaneous M/beta
directions use the actual drive D(u,q,v), full vector-value surprise in
gain, focus/attention, returned inputs, all relations and their correlations.
Neither inverse matrix multiplication nor these local derivatives asserts
a universal coordinate sign or an eventual probability/calibration sign.
U: none. -/
@[clause "15.16" 6]
theorem result_15_16_6_L532 (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) : DifferentialConclusions E i :=
  complete_differential E t i H

end
end MindFormal

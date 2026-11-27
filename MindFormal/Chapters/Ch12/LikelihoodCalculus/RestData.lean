import MindFormal.Chapters.Ch12.LikelihoodCalculus.Rest
set_option linter.style.header false

namespace MindFormal.LikelihoodCalculus
noncomputable section
open Filter Topology
open scoped BigOperators

/-- NC4's given differentiable regular rest, recorded as primitive functions,
the local rest equation and derivatives. No gain or residual conclusion is a field.
Acquired W, native focus q and every value component/horizon are held parameters. -/
structure RestComparison (C : Type*) (n : ℕ) (T Λ : Type*) [Fintype C] [DecidableEq C] where
  data : MindDriftData C n T Λ
  mode : C → ℝ
  bank : C → Fin n → T → ℝ
  W : Matrix C C ℝ
  input : ℝ → C → ℝ
  state : ℝ → C → ℝ
  time : ℝ
  inputDerivative : C → ℝ
  stateDerivative : C → ℝ
  driveDerivative : C → ℝ
  residueDerivative : C → ℝ
  transformDerivative : C → ℝ
  instrument : C → ℝ
  intercept : ℝ
  input_derivative : ∀ i, HasDerivAt (fun y ↦ input y i) (inputDerivative i) time
  state_derivative : ∀ i, HasDerivAt (fun y ↦ state y i) (stateDerivative i) time
  drive_derivative : ∀ i, HasDerivAt (fun a ↦ data.drive a (mode i) (bank i))
    (driveDerivative i) (input time i)
  residue_derivative : ∀ i, HasDerivAt (fun a ↦ data.residue (fun _ : Λ ↦ a))
    (residueDerivative i) (state time i)
  transform_derivative : ∀ i, HasDerivAt data.transform.ψ (transformDerivative i)
    (restRaw data mode bank W input state time i)
  rest_equation : ∀ᶠ y in 𝓝 time, ∀ i, state y i =
    normalizedTarget data.activity.σ data.activity.g (restSupports data mode bank W input state y) i
  regular : IsUnit (1 - restJacobian
    (pool data.activity.σ (restSupports data mode bank W input state time)) data.activity.g
    (restSupports data mode bank W input state time) transformDerivative *
      restCoupling W residueDerivative).det

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [DecidableEq C]

def RestComparison.read (R : RestComparison C n T Λ) (y : ℝ) : ℝ :=
  (∑ i, R.instrument i * R.state y i) + R.intercept

def RestComparison.jacobian (R : RestComparison C n T Λ) : Matrix C C ℝ :=
  restJacobian (pool R.data.activity.σ
    (restSupports R.data R.mode R.bank R.W R.input R.state R.time)) R.data.activity.g
      (restSupports R.data R.mode R.bank R.W R.input R.state R.time) R.transformDerivative

def RestComparison.gain (R : RestComparison C n T Λ) : ℝ :=
  ∑ i, R.instrument i * ((1 - R.jacobian * restCoupling R.W R.residueDerivative)⁻¹.mulVec
    (R.jacobian.mulVec (fun j ↦ R.driveDerivative j * R.inputDerivative j))) i

theorem RestComparison.has_gain (R : RestComparison C n T Λ) :
    HasDerivAt R.read R.gain R.time :=
  regular_rest_gain R.data R.mode R.bank R.W R.input R.state R.time
    R.inputDerivative R.stateDerivative R.driveDerivative R.residueDerivative R.transformDerivative
    R.instrument R.intercept R.input_derivative R.state_derivative R.drive_derivative
    R.residue_derivative R.transform_derivative R.rest_equation R.regular

end
end MindFormal.LikelihoodCalculus

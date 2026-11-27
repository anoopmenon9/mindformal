import MindFormal.Run.A595Trade.CompleteIto
import MindFormal.Run.A617Market.Occupation
import MindFormal.Tools.A617Market.Square

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Market
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration Filter
open A595Trade CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq
local instance (priority := low) momentSourceFintype {J : Type*} [Finite J] : Fintype J := Fintype.ofFinite J

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Diagonal entry of the ACTUAL original amplitude covariance, retaining
every source, common innovation and full received input. -/
def originalQV (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, ((E.observed.member a).amplitude
    (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a) c j)^2

structure SquareWindow (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) where
  horizon : ℝ≥0
  window : E.observed.EquationWindow hB horizon
  radius : ℝ≥0

namespace SquareWindow
variable {E} {a : A} {c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)}
  (S : SquareWindow E a c)

def state := stateLocalization (windowState E S.window a) S.radius
def rows := fun i ↦ stateLocalizedRow S.horizon (windowState E S.window a)
  (windowState_adapted E S.window a) (windowState_continuous E S.window a)
  S.radius (S.window.rows a i)
def finiteVariation := localizedFiniteVariation (windowState E S.window a)
  S.radius (windowFV E S.window a)

omit [Finite J] [Countable J] in
theorem gradient : ∀ i t ω, |stateFirst (coordinateSquare c) (S.state t ω) i| ≤ 2*S.radius := by
  intro i t ω
  rw [coordinateSquare_first]
  split_ifs
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (norm_le_pi_norm (S.state t ω) c).trans
      (stateLocalization_norm_le (windowState_continuous E S.window a) S.radius t ω)
  · simpa only [abs_zero] using mul_nonneg (by norm_num : (0:ℝ)≤2) S.radius.coe_nonneg

def innovation (ω : Ω) : ℝ := finiteStochasticTerm hB S.horizon (coordinateSquare_smooth c)
  (stateLocalization_predictable (windowState_adapted E S.window a)
    (windowState_continuous E S.window a) S.radius) S.gradient S.rows ω

def drift (ω : Ω) : ℝ :=
  StieltjesParts.localIntegral S.horizon (fun t ↦ S.finiteVariation c t ω)
    (fun t ↦ 2*S.state t ω c)
def qv (ω : Ω) : ℝ :=
  ∫ t in Ioc 0 S.horizon,rowCovDensity (S.rows c) (S.rows c) (t,ω) ∂timeMeasure
def endpoint (ω : Ω) : ℝ := S.state S.horizon ω c^2
def initial (ω : Ω) : ℝ := S.state 0 ω c^2

omit [Finite J] in
theorem ito (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U) :
    ∀ᵐ ω ∂μ,S.endpoint ω-S.initial ω=S.drift ω+S.innovation ω+S.qv ω := by
  have h := finiteRowIto_boundedGradient hB (coordinateSquare_smooth c) S.horizon S.rows
    (localizedInitial (windowState E S.window a) S.radius (E.observed.path a 0))
    S.finiteVariation S.state
    (stateLocalization_decomposition hB S.horizon (S.window.rows a) (E.observed.path a 0)
      (windowFV E S.window a) (windowState E S.window a)
      (windowState_adapted E S.window a) (windowState_continuous E S.window a)
      (window_decomposition E S.window a) S.radius)
    ((((E.observed.adapted a 0).mono (ℱ.le 0)).measurable).indicator
      ((ℱ.le 0) _ (measurableSet_stateInitialBall (windowState_adapted E S.window a) S.radius)))
    (fun i t ↦ ((localizedFiniteVariation_adapted (windowState_adapted E S.window a)
      (windowState_continuous E S.window a) (windowFV E S.window a)
      (windowFV_adapted E S.window hnull a) (windowFV_continuous E S.window a)
      S.radius i t).mono (ℱ.le t)).measurable)
    (fun i ↦ .of_forall fun ω ↦
      (localizedFiniteVariation_continuous (windowFV E S.window a)
        (windowFV_continuous E S.window a) S.radius i ω).continuousOn)
    (fun i ↦ (windowFV_variation E S.window a i).mono fun ω hω ↦
      localizedFiniteVariation_bv (windowFV E S.window a) S.horizon S.radius i ω hω)
    (stateLocalization_predictable (windowState_adapted E S.window a)
      (windowState_continuous E S.window a) S.radius)
    (.of_forall (stateLocalization_continuous (windowState_continuous E S.window a) S.radius))
    S.gradient
  filter_upwards [h] with ω hω
  simpa only [endpoint,initial,coordinateSquare,square_stieltjes,square_covariance,
    drift,innovation,qv] using hω

omit [Finite J] [Countable J] in
theorem innovation_integrable : Integrable S.innovation μ :=
  finiteStochasticTerm_integrable hB S.horizon (coordinateSquare_smooth c)
    (stateLocalization_predictable (windowState_adapted E S.window a)
      (windowState_continuous E S.window a) S.radius) S.gradient S.rows
omit [Finite J] [Countable J] in
theorem innovation_mean : (∫ ω,S.innovation ω ∂μ)=0 :=
  finiteStochasticTerm_integral_zero hB S.horizon (coordinateSquare_smooth c)
    (stateLocalization_predictable (windowState_adapted E S.window a)
      (windowState_continuous E S.window a) S.radius) S.gradient S.rows
end SquareWindow

/-- PM1's printed second-moment and stopped-expectation holds, exposed
term by term. The stops carry only the original equation rows and zero-floor
push. They add no physical reflection. In particular this is an unstopping
hold, not an inference from stationarity or a bare finite state moment.
The FV limit includes all complete writes and controls the entire stopped
finite variation. For the native signed relation/value family, no physical
boundary term is present. -/
structure QuadraticUnstopping (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) where
  sample : ℕ → SquareWindow E a c
  endpoint_integrable : ∀ k,Integrable (sample k).endpoint μ
  initial_integrable : ∀ k,Integrable (sample k).initial μ
  drift_integrable : ∀ k,Integrable (sample k).drift μ
  qv_integrable : ∀ k,Integrable (sample k).qv μ
  initial_second : Integrable (fun ω ↦ E.observed.path a 0 ω c^2) μ
  endpoint_limit : Tendsto (fun k ↦ ∫ ω,(sample k).endpoint ω ∂μ) atTop
    (𝓝 (∫ ω,E.observed.path a (τ ω) ω c^2 ∂μ))
  initial_limit : Tendsto (fun k ↦ ∫ ω,(sample k).initial ω ∂μ) atTop
    (𝓝 (∫ ω,E.observed.path a 0 ω c^2 ∂μ))
  drift_limit : Tendsto (fun k ↦ ∫ ω,(sample k).drift ω ∂μ) atTop
    (𝓝 (∫ ω,∫ t in Ioc 0 (τ ω),
      2*E.observed.path a t ω c*writer E a t ω c ∂timeMeasure ∂μ))
  qv_limit : Tendsto (fun k ↦ ∫ ω,(sample k).qv ω ∂μ) atTop
    (𝓝 (∫ ω,∫ t in Ioc 0 (τ ω),originalQV E a c t ω ∂timeMeasure ∂μ))

theorem quadratic_occupation (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U)
    (τ : Ω → ℝ≥0) (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h : QuadraticUnstopping E τ a c)
    (stationary : IdentDistrib (fun ω ↦ E.observed.path a (τ ω) ω c)
      (fun ω ↦ E.observed.path a 0 ω c) μ μ) :
    occupation (μ:=μ) τ (fun t ω ↦ 2*E.observed.path a t ω c*writer E a t ω c)+
      occupation (μ:=μ) τ (originalQV E a c)=0 := by
  have he (k : ℕ) :
      (∫ ω,(h.sample k).endpoint ω ∂μ)-(∫ ω,(h.sample k).initial ω ∂μ)=
        (∫ ω,(h.sample k).drift ω ∂μ)+(∫ ω,(h.sample k).qv ω ∂μ) := by
    have hh := integral_congr_ae ((h.sample k).ito hnull)
    have hsum := integral_add ((h.drift_integrable k).add (h.sample k).innovation_integrable)
      (h.qv_integrable k)
    have hsum' := integral_add (h.drift_integrable k) (h.sample k).innovation_integrable
    simp only [Pi.add_apply] at hsum hsum'
    rw [integral_sub (h.endpoint_integrable k) (h.initial_integrable k),
      hsum,hsum',
      (h.sample k).innovation_mean,add_zero] at hh
    exact hh
  have hl := tendsto_nhds_unique (h.endpoint_limit.sub h.initial_limit)
    ((h.drift_limit.add h.qv_limit).congr' (.of_forall fun k ↦ (he k).symm))
  have hs := (stationary.comp (measurable_id.pow_const 2)).integral_eq
  simp only [Function.comp_apply,id_eq] at hs
  rw [hs,sub_self] at hl
  unfold occupation
  rw [← add_div,← hl,zero_div]

end
end MindFormal.A617Market
